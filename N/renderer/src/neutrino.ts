// Exact inputs exported from ToE.Neutrino in foundation/ToE.lean
// by tools/neutrino-lean.ts. Units are E_P, t_P and ℓ_P, with ℏ=c=1.
import data from './neutrino-data.json' with {type:'json'}

export const flavours = ['Electron','Muon','Tau']
export const codes = ['e','mu','tau']
export const timePower = 40
export const energyPower = -19
export const endTime = 16
export const planckEV = Number(data.planckMilliEV)*1e-3
const unitEV = planckEV*10**energyPower
const massScale2 = (data.sumMicroEV*1e-6)**2 / data.squaredSum
const d = Math.sqrt(data.discriminant)
export const massSquared = [0,(data.trace-d)/2,(data.trace+d)/2].map(x=>x*massScale2)

// The generation labels are doubled half-integral Hurwitz coordinates.
// Antipodal matter rows and complex conjugation of the mixing matrix
// are distinct operations. The three non-orthogonal primes are labels,
// never substituted for the orthogonal flavour states in a probability.
export function primeRow(index: number, anti = false) {
  return (anti ? data.antiRows2 : data.rows2)[index].map(x=>x/2)
}

// H = M†M. Use the original w = (1,3,1) and η = −2π/3 branch.
// All entries lie in the commuting plane spanned by 1 and (i+j+k)/√3.
// The projector for m₁=0 is I−P/6, the other two are (P ± K/d)/12.
export const projectors = [0,-1,1].map(sign=>data.P.map((row,b)=>row.map(([p],a)=>{
  const [w,x,y,z] = data.K[b][a]
  if (x!==y || y!==z) throw Error('Flavour matrix outside the cubic phase plane')
  return sign ? [(p+sign*w/d)/12, sign*Math.sqrt(3)*x/(12*d)] : [Number(a===b)-p/6,0]
})))
const frequency = massSquared.map(m2=>m2*10**timePower/(2*unitEV*planckEV))

// The vacuum approximation is for relativistic beams. This numerical
// guard keeps m/E below 10⁻³, not a proposed lower bound on ν energies.
export const minBeamEnergy = 1e3*Math.sqrt(massSquared[2])/unitEV

// PDG 2024, §14, vacuum propagation. Apply Σ Pᵢ exp(−i mᵢ² L/(2E))
// to the prepared flavour. Retain the complex amplitudes until detection.
export function beam(source: number,anti: boolean,energy: number) {
  if (!Number.isInteger(source) || !flavours[source]) throw RangeError('Unknown initial flavour')
  if (!Number.isFinite(energy) || energy<minBeamEnergy) throw RangeError('Use a relativistic beam energy')
  const modes = projectors.map((m,i)=>({
    rate:frequency[i]/energy,
    column:m.map(row=>[row[source][0],(anti ? -1 : 1)*row[source][1]])
  }))
  function amplitudes(time: number) {
    const a = [[0,0],[0,0],[0,0]]
    for (const {rate,column} of modes) {
      const angle = rate*time, c = Math.cos(angle), s = Math.sin(angle)
      for (let k=0;k<3;k++) {
        const [re,im] = column[k]
        a[k][0] += re*c+im*s
        a[k][1] += im*c-re*s
      }
    }
    return a
  }
  const probabilities = (time: number)=>amplitudes(time).map(([re,im])=>re*re+im*im)
  return {source,anti,energy,amplitudes,probabilities,period:2*Math.PI/modes[2].rate,
    primes:flavours.map((_,i)=>primeRow(i,anti))}
}

export type Beam = ReturnType<typeof beam>

// Percentages shown together should still add to 100 after rounding.
export function percentages(probabilities: number[]) {
  const raw = probabilities.map(p=>p*1000)
  const parts = raw.map(Math.floor)
  const order = [0,1,2].sort((i,j)=>(raw[j]-parts[j])-(raw[i]-parts[i]))
  const missing = 1000 - parts.reduce((a,b)=>a+b,0)
  for (const i of order.slice(0,missing)) parts[i]++
  return parts.map(n=>(n/10).toFixed(1))
}
