"""Acceptance checks derived from the N source blocks in inventions/n/EXAMPLES.md.

Expected mathematics is a test oracle, never an input to solving the compiled
equations. Differentiation and PDE residuals use the outputs actually obtained
from those equations. The source is parsed exclusively by the Bend frontend.
"""
from __future__ import annotations

import re
import tempfile
from pathlib import Path

import sympy as sp


EXAMPLE_COUNT = 35


def source_examples(path: Path) -> dict[int, str]:
    sections = re.findall(r"^## (\d+)\. ([\s\S]*?)(?=^## |\Z)", path.read_text(), re.M)
    result = {}
    for number, body in sections:
        blocks = re.findall(r"```text\n(.*?)\n```", body, re.S)
        if not blocks:
            raise ValueError(f"example {number} has no native source")
        result[int(number)] = "\n".join(blocks) + "\n"
    if sorted(result) != list(range(1, EXAMPLE_COUNT + 1)):
        raise ValueError(f"expected the complete set of {EXAMPLE_COUNT} documented examples")
    return result


def configuration(number: int) -> tuple[dict, dict]:
    inputs = {
        1: (), 2: ('c', 'b'), 3: ('a', 'b'), 4: ('a', 'b'), 5: (), 6: (),
        7: ('x',), 8: ('a', 'b'), 9: ('c', 'b'), 10: ('a',), 11: ('x',),
        12: ('a',), 13: ('A', 'x'), 14: ('A', 'x', 'y'), 15: ('B', 'x'),
        16: ('x',), 17: ('B', 'x'), 18: ('x',), 19: ('x',), 20: ('x', 'c'),
        21: ('x',), 22: ('x', 'c'), 23: ('x', 'c'), 24: ('x', 'y'),
        25: ('x', 'y'), 26: ('x', 'y'), 27: ('t',), 28: ('x', 't'),
        29: ('x', 't'), 30: ('x', 'y'), 31: ('x', 't'), 32: ('x', 't'),
        33: ('x', 'y'), 34: ('x', 'y'), 35: ('x', 'y'),
    }[number]
    values = dict.fromkeys(inputs)
    if number == 17:
        values['B'] = sp.Integer(2)
    assumptions = {
        9: {'b': {'nonzero': True}}, 10: {'a': {'nonzero': True}},
        12: {'a': {'nonnegative': True}, 'r': {'nonnegative': True}},
        19: {'x': {'nonzero': True}},
        29: {'t': {'nonnegative': True}}, 31: {'t': {'nonnegative': True}},
    }.get(number, {})
    return values, assumptions


def expected_outputs(number: int, symbols: dict) -> dict:
    # Only the symbols needed by a particular example are accessed.
    d = symbols
    E = sp.exp
    if number == 1: return {'a': 2, 'b': 3, 'c': 5}
    if number == 2: return {'a': d['c'] - d['b']}
    if number in (3, 4): return {}
    if number == 5: return {'h': sp.Rational(1, 2), 'q': sp.Rational(1, 4), 'r': sp.Rational(1, 3)}
    if number == 6: return {'s': sp.Rational(5, 6)}
    if number == 7: return {'y': 3*d['x']}
    if number == 8: return {'A': E(d['a']), 'c': d['a']*d['b']}
    if number == 9: return {'q': d['c']/d['b']}
    if number == 10: return {'r': 1/d['a']}
    if number == 11: return {'q': d['x']**2}
    if number == 12: return {'r': sp.sqrt(d['a'])}
    if number == 13: return {'B': d['A']**d['x']}
    if number == 14: return {'B': d['A']**d['x'], 'C': d['A']**(d['x']*d['y'])}
    if number == 15: return {'u': d['x']*sp.log(d['B'])}
    if number == 16: return {'f': E(d['x'])}
    if number == 17: return {'u': d['x']*sp.log(2), 'f': 2**d['x']}
    if number == 18: return {'A': E(d['x']), 'f': E(d['x']**2)}
    if number == 19: return {'r': 1/d['x']}
    if number == 20: return {'f': E(d['x']), 'p': E(d['x']) + d['c']}
    if number == 21: return {'p': E(d['x']) - 1}
    if number == 22: return {'f': E(2*d['x']), 'h': E(2*d['x'])/2, 'p': E(2*d['x'])/2+d['c']}
    if number == 23: return {'r': sp.log(d['x']), 'p': sp.log(d['x'])+d['c']}
    if number == 24: return {'f': E(2*d['x']+3*d['y'])}
    if number == 25: return {'f': E(d['x']*d['y'])}
    if number == 26: return {'q': d['x']**2+d['y']**2}
    if number == 27: return {'f': E(-d['t'])}
    if number == 28: return {'u': E(d['x']-d['t'])}
    if number == 29:
        s = 1+4*d['t']
        return {'s': s, 'q': d['x']**2, 'r': d['x']**2/s, 'h': sp.sqrt(s), 'u': E(-d['x']**2/s)/sp.sqrt(s)}
    if number == 30: return {'u': d['x']**2-d['y']**2}
    if number == 31: return {'u': d['x']/(1+d['t'])}
    if number == 32: return {'q': d['x']-d['t']}
    if number == 33:
        x, y = d['x'], d['y']
        return {'f': x + y, 'u': x*x/2 + x*y, 'v': x*y + y*y/2, 'm': x*y*(x+y)/2}
    if number == 34:
        x, y = d['x'], d['y']
        return {'u': -2*x+y, 'v': 3*y, 'f': -2*x+4*y, 'g': 6*(-2*x+4*y), 'j': -6}
    if number == 35:
        return {'p': -d['y']/2, 'q': d['x']/2}
    raise ValueError(number)


def region_residuals(number: int, outputs: dict, symbols: dict) -> dict:
    """Exact symbolic checks on the documented polynomial scopes."""
    x, y = symbols['x'], symbols['y']
    a, b, c, d = sp.symbols('a b c d', real=True)
    if number == 33:
        f, u, v, m = (outputs[name] for name in ('f', 'u', 'v', 'm'))
        corners = (m.subs({x:b, y:d}) - m.subs({x:a, y:d})
                   - m.subs({x:b, y:c}) + m.subs({x:a, y:c}))
        return {
            'x primitive': sp.diff(u, x) - f,
            'y primitive': sp.diff(v, y) - f,
            'mixed primitive via x': sp.diff(m, y) - u,
            'mixed primitive via y': sp.diff(m, x) - v,
            'rectangle x then y': sp.integrate(f, (x,a,b), (y,c,d)) - corners,
            'rectangle y then x': sp.integrate(f, (y,c,d), (x,a,b)) - corners,
        }
    if number == 34:
        u, v, f, g, j = (outputs[name] for name in ('u', 'v', 'f', 'g', 'j'))
        jacobian = sp.Matrix((u, v)).jacobian((x, y))
        determinant = jacobian.det()
        u_slope, v_slope = jacobian[0, 0], jacobian[1, 1]
        if (v.has(x) or u_slope.free_symbols or v_slope.free_symbols
                or not u_slope.is_negative or not v_slope.is_positive):
            raise ValueError("expected a triangular affine chart with a reversed inner coordinate")
        image_u, image_v = sp.Dummy('image_u', real=True), sp.Dummy('image_v', real=True)
        source_y = (image_v - v.subs(y, 0)) / v_slope
        u_at_height = u.subs(y, source_y)
        source_x = (image_u - u_at_height.subs(x, 0)) / u_slope
        image_density = f.subs({x:source_x, y:source_y}, simultaneous=True)
        image = sp.integrate(image_density,
                             (image_u, u_at_height.subs(x,b), u_at_height.subs(x,a)),
                             (image_v, v.subs(y,c), v.subs(y,d)))
        return {
            'Jacobian determinant': determinant - j,
            'absolute determinant weight': g - f*sp.Abs(determinant),
            'affine change of variables': image - sp.integrate(g, (x,a,b), (y,c,d)),
        }
    p, q = (outputs[name] for name in ('p', 'q'))
    curl = sp.diff(q, x) - sp.diff(p, y)
    boundary = (sp.integrate(p.subs(y,c) - p.subs(y,d), (x,a,b))
                + sp.integrate(q.subs(x,b) - q.subs(x,a), (y,c,d)))
    return {'Green rectangle circulation': boundary - sp.integrate(curl, (x,a,b), (y,c,d)),
            'rectangle area from circulation': boundary - (b-a)*(d-c)}


def calculus_residuals(number: int, outputs: dict, symbols: dict) -> dict:
    d = symbols
    f, p, u = (outputs.get(k) for k in ('f', 'p', 'u'))
    diff = sp.diff
    if number == 13:
        return {'inverse logarithm with A != 1':sp.log(outputs['B'])/sp.log(d['A'])-d['x']}
    if number == 16:
        x = d['x']; return {'self derivative': diff(f, x)-f, 'second derivative': diff(f, x, 2)-f}
    if number == 17:
        return {'base two derivative': diff(f, d['x'])-sp.log(2)*f}
    if number == 18:
        x=d['x']; return {'chain rule': diff(f,x)-2*x*f, 'second derivative': diff(f,x,2)-(2+4*x*x)*f}
    if number == 19:
        return {'reciprocal derivative': diff(outputs['r'], d['x'])+1/d['x']**2}
    if number == 20:
        return {'antiderivative': diff(p,d['x'])-f, 'additive constant': diff(p,d['c'])-1}
    if number == 21:
        s=sp.Dummy('s',real=True)
        return {'antiderivative': diff(p,d['x'])-outputs['f'], 'initial value': p.subs(d['x'],0),
                'definite integral':sp.integrate(outputs['f'].subs(d['x'],s),(s,0,d['x']))-p}
    if number == 22:
        return {'antiderivative': diff(p,d['x'])-f}
    if number == 23:
        return {'logarithmic antiderivative': diff(p,d['x'])-1/d['x']}
    if number == 24:
        x,y=d['x'],d['y']
        v,w,h=sp.symbols('v w h',real=True)
        along=f.subs({x:x+h*v,y:y+h*w},simultaneous=True)
        return {'partial x':diff(f,x)-2*f,'partial y':diff(f,y)-3*f,'xx':diff(f,x,2)-4*f,'xy':diff(f,x,y)-6*f,'yx':diff(f,y,x)-6*f,'yy':diff(f,y,2)-9*f,
                'directional derivative':diff(along,h).subs(h,0)-(2*v+3*w)*f}
    if number == 25:
        x,y=d['x'],d['y']
        return {'partial x':diff(f,x)-y*f,'partial y':diff(f,y)-x*f,'mixed':diff(f,x,y)-(1+x*y)*f}
    if number == 26:
        x,y=d['x'],d['y'];q=outputs['q']
        return {'gradient x':diff(q,x)-2*x,'gradient y':diff(q,y)-2*y,'xx':diff(q,x,2)-2,'xy':diff(q,x,y),'yy':diff(q,y,2)-2}
    if number == 27:
        return {'ODE':diff(f,d['t'])+f,'initial value':f.subs(d['t'],0)-1}
    if number == 28:
        x,t=d['x'],d['t']
        return {'transport':diff(u,t)+diff(u,x),'wave':diff(u,t,2)-diff(u,x,2),'initial value':u.subs(t,0)-sp.exp(x),
                'initial time derivative':diff(u,t).subs(t,0)+sp.exp(x)}
    if number == 29:
        x,t=d['x'],d['t']
        s=outputs['s']
        return {'heat':diff(u,t)-diff(u,x,2),'initial Gaussian':u.subs(t,0)-sp.exp(-x*x),
                'explicit time derivative':diff(u,t)-(-2/s+4*x*x/s**2)*u}
    if number == 30:
        return {'Laplace':diff(u,d['x'],2)+diff(u,d['y'],2)}
    if number == 31:
        x,t=d['x'],d['t']
        return {'Burgers':diff(u,t)+u*diff(u,x),'initial value':u.subs(t,0)-x}
    if number in (33, 34, 35):
        return region_residuals(number, outputs, symbols)
    return {}


def verify_examples(root: Path | str, bend: str | None = None) -> dict:
    from .compiler import compile_file
    from .math import solve_scope

    root = Path(root)
    sources = source_examples(root/'inventions/n/EXAMPLES.md')
    results = []
    with tempfile.TemporaryDirectory(prefix='n-examples-') as tmp:
        path = Path(tmp)/'examples.n'
        path.write_text('\n'.join(sources.values()))
        ir = compile_file(path, root=root, bend=bend)
        if len(ir['scopes']) != len(sources):
            raise ValueError(f'documented examples must compile as {EXAMPLE_COUNT} separate shared scopes')
        for (number, source), scope in zip(sources.items(), ir['scopes']):
            try:
                inputs, assumptions = configuration(number)
                solved = solve_scope(scope,inputs=inputs,assumptions=assumptions)
                if solved.status != 'solved' or len(solved.solutions) != 1:
                    raise ValueError(f'expected one fully checked solution, got {solved.status}: {solved.conditions}')
                values = solved.solutions[0]
                wanted = expected_outputs(number, solved.model.symbols)
                failures = {}
                for name, expected in wanted.items():
                    if name not in values:
                        raise ValueError(f'compiler did not determine {name}')
                    difference = sp.simplify(values[name]-expected)
                    if difference != 0:
                        failures[f'output {name}'] = str(difference)
                residuals = calculus_residuals(number,values,solved.model.symbols)
                projected = {}
                if number == 32:
                    observations = [s for s in scope['statements'] if s['rhs'] is None]
                    if len(observations) != 1:
                        raise ValueError('circular example must contain its documented observation')
                    z = solved.model.value(observations[0]['lhs'],values,interpretation='circle')
                    x,t = solved.model.symbols['x'],solved.model.symbols['t']
                    k=2*sp.pi
                    projected['circular_position'] = str(z)
                    residuals.update({
                        'circular projection':z-sp.exp(sp.I*k*(x-t)),
                        'circular derivative x':sp.diff(z,x)-sp.I*k*z,
                        'circular derivative t':sp.diff(z,t)+sp.I*k*z,
                        'circular transport':sp.diff(z,t)+sp.diff(z,x),
                        'circular wave':sp.diff(z,t,2)-sp.diff(z,x,2),
                        'real wave':sp.diff(sp.re(z),t,2)-sp.diff(sp.re(z),x,2),
                    })
                for label,residual in residuals.items():
                    difference = sp.simplify(residual)
                    if difference != 0:
                        failures[label] = str(difference)
                results.append({'example':number,'status':'failed' if failures else 'verified',
                                'outputs':{k:str(values[k]) for k in wanted},
                                'projections':projected,
                                'calculus_checks':list(residuals),'failures':failures})
            except (ValueError,KeyError,RuntimeError,NotImplementedError) as error:
                results.append({'example':number,'status':'failed','error':str(error)})
    return {'status':'verified' if all(r['status']=='verified' for r in results) else 'failed',
            'example_count':len(results),'examples':results}
