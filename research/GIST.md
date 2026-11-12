# N theory in one page

## The picture

- Every prime is a **spin**.
- `τ` is one full turn.
- `ε` is the unit spin, the priorless base. One turn of `ε` is one **tick**,
  the unit of time. All spins share that one time.
- Spin `p` takes `p` ticks to complete one turn.

## One kind of expression

Everything is a power: a base, a direction, and an amount of turns.

```
2↑(3·τ)      spin 2, forward, three turns
ε↓(t·τ)      the unit spin, backward, t turns
```

The arrow says which way. The amount says how much.

## The basic facts

```
p↑τ = ε↑(p·τ)             one turn of spin p lasts p ticks
p↑(t/p·τ) = ε↑(t·τ)       where spin p is at shared time t
2↑(1/2·τ) = ε↑τ           half a turn of spin 2 is one tick
p↑(q·τ) = q↑(p·τ)         two spins measured against each other
```

- **Origin:** a completed whole number of turns.
- **Composition:** spins meeting at the origin. Spins 2 and 3 first meet
  again at `2↑(3·τ)`, `3↑(2·τ)`, which is `ε↑(6·τ)`.
- **Birth:** a tick where the earlier spins do not compose.

## Arithmetic

- **Adding** is powers one after another: `2↑τ 2↑(2·τ) = 2↑(3·τ)`.
- **Multiplying** is the base: `2↑(t·τ) = ε↑(t·τ) ε↑(t·τ)`.
- **Undoing** is the opposite arrow: `ε↑(t·τ) ε↓(t·τ) = ε↑(0·τ)`.
- **Scope:** lines written together share their letters.

  ```
  2↑(t·τ) = ε↑(u·τ)
  2↑(u·τ) = ε↑(v·τ)
  ```

## Calculus

- The **rate** of a spin is its base.
- The **integral** is the distance from zero to the chosen point.
