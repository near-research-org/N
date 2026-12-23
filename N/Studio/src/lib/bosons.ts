import { colorToPol, velFromAxisEvolution, type LatticeParticle } from '@/components/PointSandbox'

/**
 * Default "Bosons" universe: all five spin bosons laid out along the z axis at x = 0
 * so hitting Play lets you watch each one's polarity and evolution in parallel.
 */
export function createBosonsUniverse(): LatticeParticle[] {
  const red = colorToPol('red')
  const white = colorToPol('white')
  const blue = colorToPol('blue')
  const black = colorToPol('black')
  const gray = colorToPol('gray')
  const cyan = colorToPol('cyan')

  return [
    {
      id: 1,
      symbol: 'g',
      name: 'Gluon',
      ix: 0,
      iy: 0,
      iz: -4,
      pol: red,
      phase: 0,
      basePol: red,
      vel: velFromAxisEvolution('forward', 'x'),
      axis: 'x',
      evolution: 'forward',
      lastChromatic: 'red',
      trail: [],
    },
    {
      id: 2,
      symbol: 'γ',
      name: 'Photon',
      ix: 0,
      iy: 0,
      iz: -2,
      pol: white,
      phase: 1,
      basePol: red,
      vel: velFromAxisEvolution('forward', 'x'),
      axis: 'x',
      evolution: 'forward',
      lastChromatic: 'white',
      trail: [],
    },
    {
      id: 3,
      symbol: 'H',
      name: 'Higgs',
      ix: 0,
      iy: 0,
      iz: 0,
      pol: gray,
      phase: 0,
      basePol: gray,
      vel: velFromAxisEvolution('static', 'x'),
      axis: 'x',
      evolution: 'static',
      lastChromatic: 'red',
      trail: [],
    },
    {
      id: 4,
      symbol: 'W',
      name: 'W Boson',
      ix: 0,
      iy: 0,
      iz: 2,
      pol: blue,
      phase: 2,
      basePol: red,
      vel: velFromAxisEvolution('forward', 'x'),
      axis: 'x',
      evolution: 'forward',
      lastChromatic: 'blue',
      trail: [],
    },
    {
      id: 5,
      symbol: 'Z',
      name: 'Z Boson',
      ix: 0,
      iy: 0,
      iz: 4,
      pol: black,
      phase: 3,
      basePol: cyan,
      vel: velFromAxisEvolution('backward', 'x'),
      axis: 'x',
      evolution: 'backward',
      lastChromatic: 'black',
      trail: [],
    },
  ]
}
