.PHONY: check
check:
	python3 incidence.py
	python3 turning.py
	python3 field.py
	python3 wave.py
	cd ../../.. && lake env lean research/direct/quaternion-particle-math/Arithmetic.lean
	cd ../../.. && lake env lean research/direct/quaternion-particle-math/Kernel.lean
