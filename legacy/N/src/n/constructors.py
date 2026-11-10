from __future__ import annotations

from .jsonio import digest


class Codec:
    def __init__(self, registry, *, fingerprints=True):
        self.registry = registry
        self.hashes = {table: [] for table in registry["tables"]} if fingerprints else None
        self.counts = {table: 0 for table in registry["tables"]}
        self.names = []

    def transform(self, schema, value, *, decode=False, context=None):
        context = context or {}
        kind = schema["kind"]
        if kind == "definition":
            return self.transform(self.registry["definitions"][schema["definition"]], value,
                                  decode=decode, context=context)
        if kind == "dependent":
            selected = schema["cases"].get(str(context[schema["selector"]]))
            if selected is None:
                raise ValueError("Unknown dependent constructor selector")
            return self.transform(selected, value, decode=decode, context=context)
        if kind == "tagged":
            constructors = schema["constructors"]
            if decode:
                if not isinstance(value, dict) or set(value) != {"constructor", "arguments"}:
                    raise ValueError("A constructor requires its name and arguments")
                matches = [(tag, spec) for tag, spec in constructors.items()
                           if spec["constructor"] == value["constructor"]]
                if len(matches) != 1:
                    raise ValueError(f"Unknown constructor: {value['constructor']}")
                tag, spec = matches[0]
                values = self.fields(spec["fields"], value["arguments"], decode=True)
                return [int(tag), *values]
            if not isinstance(value, list) or not value or type(value[0]) is not int:
                raise ValueError("Expected a tagged kernel row")
            spec = constructors.get(str(value[0]))
            if spec is None:
                raise ValueError(f"Unknown kernel constructor tag: {value[0]}")
            if len(value) != spec["row_arity"]:
                raise ValueError(f"Wrong arity for {spec['constructor']}")
            return {"constructor": spec["constructor"],
                    "arguments": self.fields(spec["fields"], value[1:])}
        if kind == "tuple":
            return self.fields(schema["fields"], value, decode=decode)
        if kind == "list":
            if not isinstance(value, list):
                raise ValueError("Expected a list")
            return [self.transform(schema["items"], item, decode=decode) for item in value]
        if kind == "enum":
            values = schema["values"]
            if decode:
                matches = [tag for tag, name in values.items() if name == value]
                if len(matches) != 1:
                    raise ValueError(f"Unknown enum value: {value}")
                return int(matches[0])
            if type(value) is not int or str(value) not in values:
                raise ValueError(f"Unknown enum tag: {value}")
            return values[str(value)]
        if kind == "ref":
            if decode:
                if not isinstance(value, dict) or set(value) != {"ref"}:
                    raise ValueError("Expected a table reference")
                parts = value["ref"].split("/")
                if len(parts) != 2 or parts[0] != schema["table"] or not parts[1].isdigit():
                    raise ValueError(f"Invalid reference: {value}")
                result = int(parts[1])
                if str(result) != parts[1]:
                    raise ValueError("Noncanonical reference index")
                self.reference(schema["table"], result)
                return result
            self.reference(schema["table"], value)
            return {"ref": f"{schema['table']}/{value}"}
        valid = ((kind == "nat" and type(value) is int and value >= 0)
                 or (kind == "int" and type(value) is int)
                 or (kind == "bool" and type(value) is bool)
                 or (kind == "string" and isinstance(value, str)))
        if not valid or ("exclusive_maximum" in schema and value >= schema["exclusive_maximum"]):
            raise ValueError(f"Invalid {kind}: {value!r}")
        if "value" in schema and value != schema["value"]:
            raise ValueError(f"Expected {schema['value']!r}")
        return value

    def fields(self, specs, value, *, decode=False):
        if decode:
            if not isinstance(value, dict) or set(value) != {s["name"] for s in specs}:
                raise ValueError("Constructor arguments do not match the registry")
        elif not isinstance(value, list) or len(value) != len(specs):
            raise ValueError("Wrong constructor tuple arity")
        context = {}
        result = [] if decode else {}
        for index, spec in enumerate(specs):
            item = value[spec["name"]] if decode else value[index]
            transformed = self.transform(spec, item, decode=decode, context=context)
            context[spec["name"]] = transformed if decode else item
            if decode:
                result.append(transformed)
            else:
                result[spec["name"]] = transformed
        return result

    def reference(self, table, index):
        if type(index) is not int or index < 0 or index >= self.counts[table]:
            raise ValueError(f"Unknown or forward reference: {table}/{index}")
        return self.hashes[table][index].hex() if self.hashes is not None else None

    def structural(self, value):
        if self.hashes is None:
            raise ValueError("Structural fingerprints are disabled for this decoder")
        if isinstance(value, dict):
            if set(value) == {"ref"}:
                table, index = value["ref"].split("/")
                return {"ref_hash": self.reference(table, int(index))}
            return {key: self.structural(item) for key, item in value.items()}
        if isinstance(value, list):
            return [self.structural(item) for item in value]
        return value

    def row(self, table, value, *, decode=False):
        encoded = value if decode else self.transform(self.registry["tables"][table], value)
        raw = self.transform(self.registry["tables"][table], value, decode=True) if decode else value
        fingerprint = digest(self.structural(encoded)) if self.hashes is not None else None
        if self.hashes is not None:
            self.hashes[table].append(bytes.fromhex(fingerprint))
        self.counts[table] += 1
        if table == "names":
            self.names.append("" if raw[0] == 0 else
                              ".".join(filter(None, [self.names[raw[1]], str(raw[2])])))
        return raw if decode else encoded, fingerprint
