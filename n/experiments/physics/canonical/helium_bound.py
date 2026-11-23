"""Certified variational bounds on the clamped-nucleus helium Coulomb row."""


def _temple_bound(sp, z, coords, basis, overlap, energy, ritz_endpoint):
    # The independent charge-2 Coulomb electrons have lowest spatial energy -4
    # and second minmax level -2-2/4=-5/2 Hartree. Adding positive repulsion
    # increases the second level. Work in the symmetric spin-singlet sector.
    a, b, u = coords
    count = len(basis)
    # Inverse iteration at the rational Ritz enclosure endpoint, seeded by the
    # product state. Round the trial coefficients to dyadic rationals solely
    # to shorten the certificate. All expectations below use those exact values.
    seed = sp.eye(count)[:, 0]
    vector = (energy-ritz_endpoint*overlap).inv()*overlap*seed
    coefficients = [sp.floor(1024*v/vector[0] + sp.Rational(1, 2))/1024
                    for v in vector]
    p = sum(c*f for c, f in zip(coefficients, basis))
    vector = sp.Matrix(coefficients)
    mean = vector.dot(energy*vector)/vector.dot(overlap*vector)

    # Apply the differential Hamiltonian to exp(-z(a+b))p and divide out the
    # exponential. These are the radial and angular terms of both Laplacians.
    pa, pb, pu = sp.diff(p, a), sp.diff(p, b), sp.diff(p, u)
    ca = (a*a-b*b+u*u)/(2*a*u)
    cb = (b*b-a*a+u*u)/(2*b*u)
    hp = -(sp.diff(pa, a)+sp.diff(pb, b))/2 - sp.diff(pu, u)
    hp += z*(pa+pb)-z*z*p
    hp += ((z-2)*p-pa)/a + ((z-2)*p-pb)/b + (p-2*pu)/u
    hp -= ca*(sp.diff(pu, a)-z*pu) + cb*(sp.diff(pu, b)-z*pu)

    # s=a+b, x=|a-b|/s, y=u/s. The angular domain is 0 <= x <= y <= 1,
    # and the measure is proportional to s^5 (1-x²)y ds dx dy.
    s, x, y = sp.symbols("s x y")
    angular_coordinates = {a: s*(1+x)/2, b: s*(1-x)/2, u: s*y}
    trial = sp.Poly(p.xreplace(angular_coordinates), s, x, y)
    numerator = sp.Poly(sp.cancel(hp.xreplace(angular_coordinates)*s**2*(1-x*x)*y),
                        s, x, y)

    def ordinary_moment(poly, radial_power):
        return sum(c*sp.factorial(k+radial_power)/(2*z)**(k+radial_power+1)
                   / (i+1)/(i+j+2) for (k, i, j), c in poly.terms())

    norm = ordinary_moment(trial**2 * sp.Poly((1-x*x)*y, s, x, y), 5)
    if ordinary_moment(trial*numerator, 3)/norm != mean:
        raise ValueError("The differential and variational helium energies disagree.")

    # Angular moment of x^i y^(j-1)/(1-x²) over the triangle. When j>0,
    # the y integral gives (1-x^j)/j. Cancel (1-x) and use
    # B_m = integral_0^1 x^m/(1+x) dx = 1/m - B_(m-1), B_0=log(2).
    # At j=0 the y integral is -log(x); only even i occur by exchange symmetry.
    square = numerator**2
    reciprocal_moments = [sp.log(2)]
    for m in range(1, square.degree(x)+square.degree(y)+1):
        reciprocal_moments.append(sp.Rational(1, m)-reciprocal_moments[-1])

    def angular_moment(i, j):
        if j:
            return sum(reciprocal_moments[i:i+j])/j
        if i % 2:
            raise ValueError("Unexpected odd power in the exchange-symmetric residual.")
        return sp.pi**2/8 - sum(sp.Rational(1, n*n) for n in range(1, i, 2))

    mean_square = sum(c*sp.factorial(k+1)/(2*z)**(k+2)*angular_moment(i, j)
                      for (k, i, j), c in square.terms())/norm
    variance = sp.expand(mean_square-mean**2)
    gap = -sp.Rational(5, 2)-mean
    if gap <= 0 or variance.is_positive is not True:
        raise ValueError("The helium Temple certificate is not applicable.")
    lower_energy = mean-variance/gap
    return sp.expand(-4-2*lower_energy), mean, variance, coefficients


def helium_ionization_bound(sp):
    # Atomic units: one Hartree = two Rydbergs, and the He+ threshold is -2 Hartree.
    # Keep the screened exponent in layers.py. Enlarge its symmetric spin-singlet
    # trial space by polynomials in the actual inter-electron distances.
    z = sp.Rational(27, 16)
    a, b, u = sp.symbols("r1 r2 r12")
    total, difference = a + b, a - b
    basis = [1, total, u, difference**2, total**2, u**2]
    x, y, w = sp.symbols("x y w")
    perimetric = {a: (y + w)/2, b: (x + w)/2, u: (x + y)/2}

    def integral(polynomial):
        # After angular integration the measure is 8 pi² a b u da db du.
        # The positive perimetric octant has Jacobian 1/4. The common factor
        # 2 pi² cancels between H and S. The remaining weight is exp[-z(x+y+2w)].
        terms = sp.Poly(polynomial.xreplace(perimetric), x, y, w).terms()
        return sum(c * sp.factorial(i) * sp.factorial(j) * sp.factorial(k)
                   / (z**(i+j+2) * (2*z)**(k+1)) for (i, j, k), c in terms)

    count = len(basis)
    overlap = sp.zeros(count)
    energy = sp.zeros(count)
    for i, p in enumerate(basis):
        for j in range(i + 1):
            q = basis[j]
            pa, pb, pu = sp.diff(p, a) - z*p, sp.diff(p, b) - z*p, sp.diff(p, u)
            qa, qb, qu = sp.diff(q, a) - z*q, sp.diff(q, b) - z*q, sp.diff(q, u)
            # The two electron gradients have direction cosines (a²-b²+u²)/(2au)
            # and (b²-a²+u²)/(2bu) with their respective gradients of u.
            kinetic = a*b*u*((pa*qa + pb*qb)/2 + pu*qu)
            kinetic += b*(a*a-b*b+u*u)*(pa*qu + pu*qa)/4
            kinetic += a*(b*b-a*a+u*u)*(pb*qu + pu*qb)/4
            potential = (-2*(a+b)*u + a*b)*p*q
            overlap[i, j] = overlap[j, i] = integral(a*b*u*p*q)
            energy[i, j] = energy[j, i] = integral(kinetic + potential)

    if overlap.is_positive_definite is not True:
        raise ValueError("Helium trial basis is not certified independent.")
    original_bound = -4 - 2*energy[0, 0]/overlap[0, 0]
    if original_bound != sp.Rational(217, 128):
        raise ValueError("The product-state calculation does not match the archived screened state.")
    eigenvalue = sp.Symbol("E")
    polynomial = (overlap.inv()*energy).charpoly(eigenvalue).as_poly()
    roots = polynomial.intervals(eps=sp.Rational(1, 10**12))
    if sum(multiplicity for _, multiplicity in roots) != count:
        raise ValueError("Incomplete helium Ritz spectrum.")
    (lower, upper), _ = roots[0]
    # E_ground <= E_Ritz <= upper. Thus I/Ry = -4 - 2 E_ground >= -4 - 2 upper.
    bound = -4 - 2*upper
    if bound <= original_bound:
        raise ValueError("The correlated trial space did not improve the ionization lower bound.")
    upper_bound, trial_mean, trial_variance, coefficients = _temple_bound(
        sp, z, (a, b, u), basis, overlap, energy, upper)
    if (upper_bound-bound).is_positive is not True:
        raise ValueError("The helium ionization enclosure is inconsistent.")
    return {
        "basis": "conditional", "units": "1",
        "rows": ["atomic.ionization.he.neutral", "atomic.rydberg_constant"],
        "observable": "neutral-helium ionization energy divided by h*c*R_infinity",
        "relation": "interval", "certified_lower_bound": str(bound),
        "certified_upper_bound": str(upper_bound), "upper_bound_approx": float(upper_bound),
        "lower_bound_approx": float(bound), "original_product_bound": str(original_bound),
        "ritz_hartree_enclosure": [str(lower), str(upper)],
        "ritz_polynomial": str(polynomial.monic().as_expr()),
        "trial_space": "exp[-(27/16)(r1+r2)] times {1, r1+r2, r12, (r1-r2)^2, (r1+r2)^2, r12^2}",
        "temple_trial_coefficients_in_basis_order": [str(c) for c in coefficients],
        "temple_mean_hartree": str(trial_mean),
        "temple_variance_hartree_squared": str(trial_variance),
        "second_spatial_minmax_lower_hartree": "-5/2",
        "source": "n/experiments/physics/ToE/src/suite/layers.py",
        "assumptions": ["Clamped nucleus of charge +2, nonrelativistic two-electron Coulomb Hamiltonian.",
                        "Both inequalities hold for this Hamiltonian before finite nuclear mass, relativistic, and radiative corrections."],
    }
