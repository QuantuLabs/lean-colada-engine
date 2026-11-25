# lean-colada-engine

Lean 4 specifications and machine-checked proofs for the money arithmetic of
[colada-engine](https://github.com/QuantuLabs/colada-engine), the risk engine of Colada.

Work in progress. `docs/SCOPE.md` lists, function by function, what is specified, what is
proven, and what is not.

## Check it yourself

```bash
./scripts/check.sh
```

Lean's kernel checks every proof during the build. The script then refuses `sorry`,
added axioms and `native_decide`. Toolchain: `lean-toolchain`. No dependency.

## License

Apache-2.0. See `LICENSE` and `NOTICE`.
