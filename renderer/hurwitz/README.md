# Hurwitz units and integers

Run `npm ci --prefix renderer` and `node n serve` from the repository root, then open http://127.0.0.1:4173/hurwitz in a browser. Both tables work offline and follow the system theme.

The left table keeps the 24 units in the original order and colours. The three blocks contain half-units with an even number of negative signs, half-units with an odd number of negative signs and the eight signed axes.

The right table lists Hurwitz integers in order of increasing norm. Each parenthesized group is a single number in w, x, y, z order. Read across a line and continue on the next. The width of the window determines how many fit on one line. Count gives the total number of distinct integers of that norm. Prime marks a group whose norm is a prime number. Norm 1 repeats the left table in the same order.

Scroll in the right table to generate the next groups. With that table focused, Page Down and Page Up move through the list, and Home returns to zero. The page starts with norms 0 through 6. There is no preset last norm. How far you can scroll depends on browser memory and maximum scroll height.

## Enumeration

The norm is w² + x² + y² + z². For exact enumeration, the model doubles the four coordinates. The resulting integers must be either all even or all odd. It pairs two sums of two squares of the same coordinate parity to reach four times the requested norm, then expands signs once for each nonzero coordinate. This enumerates each allowed tuple once. The table divides the coordinates by two for display.

## Reproduce

After installing the renderer dependencies, run the following in `renderer/hurwitz` for a standalone offline file.

```sh
node check-integers.cjs
node build.mjs Hurwitz-Integers.html
```

The test compares every coordinate through norm 16 against an independent search, checks additional counts through norm 128 and verifies the unit order, prime labels and fraction formatting. The source includes the Geist typeface and its license.
