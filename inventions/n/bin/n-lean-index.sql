-- The Lean scan streams tab-delimited scopes. SQLite imports each entire
-- record, indexes its conclusion keys and checks the scan totals before use.
PRAGMA synchronous = OFF;
CREATE TEMP TABLE entry (line TEXT NOT NULL);
CREATE TEMP TABLE arithmetic_input (line TEXT NOT NULL);
CREATE TEMP TABLE count_input (value INTEGER NOT NULL);
.mode ascii
.separator "\x1f" "\n"
.import --schema temp rules.tsv entry
.import --schema temp catalog arithmetic_input
.import --schema temp counts.tsv count_input
BEGIN;
CREATE TABLE rules(name TEXT PRIMARY KEY, lhs TEXT, rhs TEXT, scope BLOB NOT NULL) WITHOUT ROWID;
CREATE TABLE exact(name TEXT PRIMARY KEY, scope TEXT NOT NULL) WITHOUT ROWID;
CREATE TABLE arithmetic(name TEXT PRIMARY KEY, scope TEXT NOT NULL) WITHOUT ROWID;
CREATE TEMP VIEW scan AS SELECT rowid AS id, substr(line, 1, 1) AS module, substr(line, 3) AS scope FROM entry;
INSERT INTO exact SELECT substr(scope, 1, instr(scope, char(9)) - 1), scope FROM scan WHERE module IN ('E','e');
INSERT INTO arithmetic SELECT substr(line, 1, instr(line, char(9)) - 1), line FROM arithmetic_input WHERE line <> '';
WITH RECURSIVE
    field(id, number, value, rest) AS (
        SELECT id, 0, '', scope FROM scan WHERE module IN ('M','D')
        UNION ALL
        SELECT id, number + 1, substr(rest, 1, instr(rest, char(9)) - 1),
               substr(rest, instr(rest, char(9)) + 1)
          FROM field WHERE number < 7 AND instr(rest, char(9)) > 0
    ),
    unpacked AS (
        SELECT id, max(value) FILTER (WHERE number = 1) AS name,
               max(value) FILTER (WHERE number = 2) AS mode,
               max(value) FILTER (WHERE number = 6) AS lhs,
               max(value) FILTER (WHERE number = 7) AS rhs
          FROM field GROUP BY id
    )
INSERT INTO rules SELECT name, lhs, rhs, scope FROM unpacked JOIN scan ON scan.id = unpacked.id
 WHERE mode = 'typed' AND lhs IS NOT NULL AND rhs IS NOT NULL;
CREATE INDEX conclusions ON rules(lhs, rhs);
CREATE TEMP TABLE scan_ok(ok INTEGER CHECK(ok = 1));
INSERT INTO scan_ok VALUES(
    (SELECT count(*) FROM count_input) = 4
    AND (SELECT count(*) FROM scan WHERE module NOT IN ('M','D','E','e')) = 0
    AND (SELECT count(*) FROM rules) = (SELECT value FROM count_input WHERE rowid = 1)
    AND (SELECT count(*) FROM scan WHERE module = 'M') = (SELECT value FROM count_input WHERE rowid = 2)
    AND (SELECT count(*) FROM scan WHERE module = 'E') = (SELECT value FROM count_input WHERE rowid = 3)
    AND (SELECT value FROM count_input WHERE rowid = 4) > 0
);
COMMIT;
WITH totals AS (
    SELECT (SELECT value FROM count_input WHERE rowid = 2) +
           (SELECT count(*) FROM scan AS s WHERE module = 'E' AND NOT EXISTS (
                 SELECT 1 FROM rules WHERE name = substr(s.scope, 1, instr(s.scope, char(9)) - 1))) AS registered,
           (SELECT value FROM count_input WHERE rowid = 4) AS total
)
SELECT printf('Exact Mathlib statements stored in N: %,d/%,d (%.6f%%).',
              registered, total, 100.0 * registered / total) FROM totals;
