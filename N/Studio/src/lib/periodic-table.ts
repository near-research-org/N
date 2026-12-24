export type ElementCategory =
  | 'nonmetal'
  | 'noble'
  | 'alkali'
  | 'alkaline'
  | 'metalloid'
  | 'halogen'
  | 'post-transition'
  | 'transition'
  | 'lanthanide'
  | 'actinide'

export interface PeriodicElement {
  z: number
  symbol: string
  name: string
  massNumber: number
  row: number
  col: number
  category: ElementCategory
  shells: readonly number[]
}

const SUPERSCRIPTS: Record<string, string> = {
  '0': '⁰',
  '1': '¹',
  '2': '²',
  '3': '³',
  '4': '⁴',
  '5': '⁵',
  '6': '⁶',
  '7': '⁷',
  '8': '⁸',
  '9': '⁹',
}

export function toSuperscript(n: number): string {
  return String(n)
    .split('')
    .map(ch => SUPERSCRIPTS[ch] ?? ch)
    .join('')
}

export function nuclideSymbol(massNumber: number, symbol: string): string {
  return `${toSuperscript(massNumber)}${symbol}`
}

type RawRow = readonly [number, string, string, number, number, number, ElementCategory, readonly number[]]

const RAW_ELEMENTS: readonly RawRow[] = [
  [1, 'H', 'Hydrogen', 1, 1, 1, 'nonmetal', [1]],
  [2, 'He', 'Helium', 4, 1, 18, 'noble', [2]],
  [3, 'Li', 'Lithium', 7, 2, 1, 'alkali', [2, 1]],
  [4, 'Be', 'Beryllium', 9, 2, 2, 'alkaline', [2, 2]],
  [5, 'B', 'Boron', 11, 2, 13, 'metalloid', [2, 3]],
  [6, 'C', 'Carbon', 12, 2, 14, 'nonmetal', [2, 4]],
  [7, 'N', 'Nitrogen', 14, 2, 15, 'nonmetal', [2, 5]],
  [8, 'O', 'Oxygen', 16, 2, 16, 'nonmetal', [2, 6]],
  [9, 'F', 'Fluorine', 19, 2, 17, 'halogen', [2, 7]],
  [10, 'Ne', 'Neon', 20, 2, 18, 'noble', [2, 8]],
  [11, 'Na', 'Sodium', 23, 3, 1, 'alkali', [2, 8, 1]],
  [12, 'Mg', 'Magnesium', 24, 3, 2, 'alkaline', [2, 8, 2]],
  [13, 'Al', 'Aluminium', 27, 3, 13, 'post-transition', [2, 8, 3]],
  [14, 'Si', 'Silicon', 28, 3, 14, 'metalloid', [2, 8, 4]],
  [15, 'P', 'Phosphorus', 31, 3, 15, 'nonmetal', [2, 8, 5]],
  [16, 'S', 'Sulfur', 32, 3, 16, 'nonmetal', [2, 8, 6]],
  [17, 'Cl', 'Chlorine', 35, 3, 17, 'halogen', [2, 8, 7]],
  [18, 'Ar', 'Argon', 40, 3, 18, 'noble', [2, 8, 8]],
  [19, 'K', 'Potassium', 39, 4, 1, 'alkali', [2, 8, 8, 1]],
  [20, 'Ca', 'Calcium', 40, 4, 2, 'alkaline', [2, 8, 8, 2]],
  [21, 'Sc', 'Scandium', 45, 4, 3, 'transition', [2, 8, 9, 2]],
  [22, 'Ti', 'Titanium', 48, 4, 4, 'transition', [2, 8, 10, 2]],
  [23, 'V', 'Vanadium', 51, 4, 5, 'transition', [2, 8, 11, 2]],
  [24, 'Cr', 'Chromium', 52, 4, 6, 'transition', [2, 8, 13, 1]],
  [25, 'Mn', 'Manganese', 55, 4, 7, 'transition', [2, 8, 13, 2]],
  [26, 'Fe', 'Iron', 56, 4, 8, 'transition', [2, 8, 14, 2]],
  [27, 'Co', 'Cobalt', 59, 4, 9, 'transition', [2, 8, 15, 2]],
  [28, 'Ni', 'Nickel', 58, 4, 10, 'transition', [2, 8, 16, 2]],
  [29, 'Cu', 'Copper', 63, 4, 11, 'transition', [2, 8, 18, 1]],
  [30, 'Zn', 'Zinc', 64, 4, 12, 'transition', [2, 8, 18, 2]],
  [31, 'Ga', 'Gallium', 69, 4, 13, 'post-transition', [2, 8, 18, 3]],
  [32, 'Ge', 'Germanium', 74, 4, 14, 'metalloid', [2, 8, 18, 4]],
  [33, 'As', 'Arsenic', 75, 4, 15, 'metalloid', [2, 8, 18, 5]],
  [34, 'Se', 'Selenium', 80, 4, 16, 'nonmetal', [2, 8, 18, 6]],
  [35, 'Br', 'Bromine', 79, 4, 17, 'halogen', [2, 8, 18, 7]],
  [36, 'Kr', 'Krypton', 84, 4, 18, 'noble', [2, 8, 18, 8]],
  [37, 'Rb', 'Rubidium', 85, 5, 1, 'alkali', [2, 8, 18, 8, 1]],
  [38, 'Sr', 'Strontium', 88, 5, 2, 'alkaline', [2, 8, 18, 8, 2]],
  [39, 'Y', 'Yttrium', 89, 5, 3, 'transition', [2, 8, 18, 9, 2]],
  [40, 'Zr', 'Zirconium', 90, 5, 4, 'transition', [2, 8, 18, 10, 2]],
  [41, 'Nb', 'Niobium', 93, 5, 5, 'transition', [2, 8, 18, 12, 1]],
  [42, 'Mo', 'Molybdenum', 98, 5, 6, 'transition', [2, 8, 18, 13, 1]],
  [43, 'Tc', 'Technetium', 98, 5, 7, 'transition', [2, 8, 18, 13, 2]],
  [44, 'Ru', 'Ruthenium', 102, 5, 8, 'transition', [2, 8, 18, 15, 1]],
  [45, 'Rh', 'Rhodium', 103, 5, 9, 'transition', [2, 8, 18, 16, 1]],
  [46, 'Pd', 'Palladium', 106, 5, 10, 'transition', [2, 8, 18, 18]],
  [47, 'Ag', 'Silver', 107, 5, 11, 'transition', [2, 8, 18, 18, 1]],
  [48, 'Cd', 'Cadmium', 114, 5, 12, 'transition', [2, 8, 18, 18, 2]],
  [49, 'In', 'Indium', 115, 5, 13, 'post-transition', [2, 8, 18, 18, 3]],
  [50, 'Sn', 'Tin', 120, 5, 14, 'post-transition', [2, 8, 18, 18, 4]],
  [51, 'Sb', 'Antimony', 121, 5, 15, 'metalloid', [2, 8, 18, 18, 5]],
  [52, 'Te', 'Tellurium', 130, 5, 16, 'metalloid', [2, 8, 18, 18, 6]],
  [53, 'I', 'Iodine', 127, 5, 17, 'halogen', [2, 8, 18, 18, 7]],
  [54, 'Xe', 'Xenon', 132, 5, 18, 'noble', [2, 8, 18, 18, 8]],
  [55, 'Cs', 'Cesium', 133, 6, 1, 'alkali', [2, 8, 18, 18, 8, 1]],
  [56, 'Ba', 'Barium', 138, 6, 2, 'alkaline', [2, 8, 18, 18, 8, 2]],
  [57, 'La', 'Lanthanum', 139, 9, 4, 'lanthanide', [2, 8, 18, 18, 9, 2]],
  [58, 'Ce', 'Cerium', 140, 9, 5, 'lanthanide', [2, 8, 18, 19, 9, 2]],
  [59, 'Pr', 'Praseodymium', 141, 9, 6, 'lanthanide', [2, 8, 18, 21, 8, 2]],
  [60, 'Nd', 'Neodymium', 142, 9, 7, 'lanthanide', [2, 8, 18, 22, 8, 2]],
  [61, 'Pm', 'Promethium', 145, 9, 8, 'lanthanide', [2, 8, 18, 23, 8, 2]],
  [62, 'Sm', 'Samarium', 152, 9, 9, 'lanthanide', [2, 8, 18, 24, 8, 2]],
  [63, 'Eu', 'Europium', 153, 9, 10, 'lanthanide', [2, 8, 18, 25, 8, 2]],
  [64, 'Gd', 'Gadolinium', 158, 9, 11, 'lanthanide', [2, 8, 18, 25, 9, 2]],
  [65, 'Tb', 'Terbium', 159, 9, 12, 'lanthanide', [2, 8, 18, 27, 8, 2]],
  [66, 'Dy', 'Dysprosium', 164, 9, 13, 'lanthanide', [2, 8, 18, 28, 8, 2]],
  [67, 'Ho', 'Holmium', 165, 9, 14, 'lanthanide', [2, 8, 18, 29, 8, 2]],
  [68, 'Er', 'Erbium', 166, 9, 15, 'lanthanide', [2, 8, 18, 30, 8, 2]],
  [69, 'Tm', 'Thulium', 169, 9, 16, 'lanthanide', [2, 8, 18, 31, 8, 2]],
  [70, 'Yb', 'Ytterbium', 174, 9, 17, 'lanthanide', [2, 8, 18, 32, 8, 2]],
  [71, 'Lu', 'Lutetium', 175, 9, 18, 'lanthanide', [2, 8, 18, 32, 9, 2]],
  [72, 'Hf', 'Hafnium', 180, 6, 4, 'transition', [2, 8, 18, 32, 10, 2]],
  [73, 'Ta', 'Tantalum', 181, 6, 5, 'transition', [2, 8, 18, 32, 11, 2]],
  [74, 'W', 'Tungsten', 184, 6, 6, 'transition', [2, 8, 18, 32, 12, 2]],
  [75, 'Re', 'Rhenium', 187, 6, 7, 'transition', [2, 8, 18, 32, 13, 2]],
  [76, 'Os', 'Osmium', 192, 6, 8, 'transition', [2, 8, 18, 32, 14, 2]],
  [77, 'Ir', 'Iridium', 193, 6, 9, 'transition', [2, 8, 18, 32, 15, 2]],
  [78, 'Pt', 'Platinum', 195, 6, 10, 'transition', [2, 8, 18, 32, 17, 1]],
  [79, 'Au', 'Gold', 197, 6, 11, 'transition', [2, 8, 18, 32, 18, 1]],
  [80, 'Hg', 'Mercury', 202, 6, 12, 'transition', [2, 8, 18, 32, 18, 2]],
  [81, 'Tl', 'Thallium', 205, 6, 13, 'post-transition', [2, 8, 18, 32, 18, 3]],
  [82, 'Pb', 'Lead', 208, 6, 14, 'post-transition', [2, 8, 18, 32, 18, 4]],
  [83, 'Bi', 'Bismuth', 209, 6, 15, 'post-transition', [2, 8, 18, 32, 18, 5]],
  [84, 'Po', 'Polonium', 209, 6, 16, 'post-transition', [2, 8, 18, 32, 18, 6]],
  [85, 'At', 'Astatine', 210, 6, 17, 'halogen', [2, 8, 18, 32, 18, 7]],
  [86, 'Rn', 'Radon', 222, 6, 18, 'noble', [2, 8, 18, 32, 18, 8]],
  [87, 'Fr', 'Francium', 223, 7, 1, 'alkali', [2, 8, 18, 32, 18, 8, 1]],
  [88, 'Ra', 'Radium', 226, 7, 2, 'alkaline', [2, 8, 18, 32, 18, 8, 2]],
  [89, 'Ac', 'Actinium', 227, 10, 4, 'actinide', [2, 8, 18, 32, 18, 9, 2]],
  [90, 'Th', 'Thorium', 232, 10, 5, 'actinide', [2, 8, 18, 32, 18, 10, 2]],
  [91, 'Pa', 'Protactinium', 231, 10, 6, 'actinide', [2, 8, 18, 32, 20, 9, 2]],
  [92, 'U', 'Uranium', 238, 10, 7, 'actinide', [2, 8, 18, 32, 21, 9, 2]],
  [93, 'Np', 'Neptunium', 237, 10, 8, 'actinide', [2, 8, 18, 32, 22, 9, 2]],
  [94, 'Pu', 'Plutonium', 244, 10, 9, 'actinide', [2, 8, 18, 32, 24, 8, 2]],
  [95, 'Am', 'Americium', 243, 10, 10, 'actinide', [2, 8, 18, 32, 25, 8, 2]],
  [96, 'Cm', 'Curium', 247, 10, 11, 'actinide', [2, 8, 18, 32, 25, 9, 2]],
  [97, 'Bk', 'Berkelium', 247, 10, 12, 'actinide', [2, 8, 18, 32, 27, 8, 2]],
  [98, 'Cf', 'Californium', 251, 10, 13, 'actinide', [2, 8, 18, 32, 28, 8, 2]],
  [99, 'Es', 'Einsteinium', 252, 10, 14, 'actinide', [2, 8, 18, 32, 29, 8, 2]],
  [100, 'Fm', 'Fermium', 257, 10, 15, 'actinide', [2, 8, 18, 32, 30, 8, 2]],
  [101, 'Md', 'Mendelevium', 258, 10, 16, 'actinide', [2, 8, 18, 32, 31, 8, 2]],
  [102, 'No', 'Nobelium', 259, 10, 17, 'actinide', [2, 8, 18, 32, 32, 8, 2]],
  [103, 'Lr', 'Lawrencium', 266, 10, 18, 'actinide', [2, 8, 18, 32, 32, 8, 3]],
  [104, 'Rf', 'Rutherfordium', 267, 7, 4, 'transition', [2, 8, 18, 32, 32, 10, 2]],
  [105, 'Db', 'Dubnium', 268, 7, 5, 'transition', [2, 8, 18, 32, 32, 11, 2]],
  [106, 'Sg', 'Seaborgium', 269, 7, 6, 'transition', [2, 8, 18, 32, 32, 12, 2]],
  [107, 'Bh', 'Bohrium', 270, 7, 7, 'transition', [2, 8, 18, 32, 32, 13, 2]],
  [108, 'Hs', 'Hassium', 277, 7, 8, 'transition', [2, 8, 18, 32, 32, 14, 2]],
  [109, 'Mt', 'Meitnerium', 278, 7, 9, 'transition', [2, 8, 18, 32, 32, 15, 2]],
  [110, 'Ds', 'Darmstadtium', 281, 7, 10, 'transition', [2, 8, 18, 32, 32, 17, 1]],
  [111, 'Rg', 'Roentgenium', 282, 7, 11, 'transition', [2, 8, 18, 32, 32, 18, 1]],
  [112, 'Cn', 'Copernicium', 285, 7, 12, 'transition', [2, 8, 18, 32, 32, 18, 2]],
  [113, 'Nh', 'Nihonium', 286, 7, 13, 'post-transition', [2, 8, 18, 32, 32, 18, 3]],
  [114, 'Fl', 'Flerovium', 289, 7, 14, 'post-transition', [2, 8, 18, 32, 32, 18, 4]],
  [115, 'Mc', 'Moscovium', 290, 7, 15, 'post-transition', [2, 8, 18, 32, 32, 18, 5]],
  [116, 'Lv', 'Livermorium', 293, 7, 16, 'post-transition', [2, 8, 18, 32, 32, 18, 6]],
  [117, 'Ts', 'Tennessine', 294, 7, 17, 'halogen', [2, 8, 18, 32, 32, 18, 7]],
  [118, 'Og', 'Oganesson', 294, 7, 18, 'noble', [2, 8, 18, 32, 32, 18, 8]],
]

export const PERIODIC_ELEMENTS: readonly PeriodicElement[] = RAW_ELEMENTS.map(
  ([z, symbol, name, massNumber, row, col, category, shells]) => ({
    z,
    symbol,
    name,
    massNumber,
    row,
    col,
    category,
    shells,
  }),
)

export const PERIODIC_ELEMENT_BY_Z = new Map<number, PeriodicElement>(
  PERIODIC_ELEMENTS.map(e => [e.z, e]),
)

export const CATEGORY_STYLE: Record<ElementCategory, { label: string; badge: string; tile: string }> = {
  nonmetal: {
    label: 'Nonmetal',
    badge: 'bg-emerald-500/15 text-emerald-700 dark:text-emerald-300',
    tile: 'border-emerald-500/30 bg-emerald-500/10 hover:bg-emerald-500/20',
  },
  noble: {
    label: 'Noble Gas',
    badge: 'bg-sky-500/15 text-sky-700 dark:text-sky-300',
    tile: 'border-sky-500/30 bg-sky-500/10 hover:bg-sky-500/20',
  },
  alkali: {
    label: 'Alkali Metal',
    badge: 'bg-rose-500/15 text-rose-700 dark:text-rose-300',
    tile: 'border-rose-500/30 bg-rose-500/10 hover:bg-rose-500/20',
  },
  alkaline: {
    label: 'Alkaline Earth',
    badge: 'bg-amber-500/15 text-amber-700 dark:text-amber-300',
    tile: 'border-amber-500/30 bg-amber-500/10 hover:bg-amber-500/20',
  },
  metalloid: {
    label: 'Metalloid',
    badge: 'bg-teal-500/15 text-teal-700 dark:text-teal-300',
    tile: 'border-teal-500/30 bg-teal-500/10 hover:bg-teal-500/20',
  },
  halogen: {
    label: 'Halogen',
    badge: 'bg-cyan-500/15 text-cyan-700 dark:text-cyan-300',
    tile: 'border-cyan-500/30 bg-cyan-500/10 hover:bg-cyan-500/20',
  },
  'post-transition': {
    label: 'Post-Transition',
    badge: 'bg-indigo-500/15 text-indigo-700 dark:text-indigo-300',
    tile: 'border-indigo-500/30 bg-indigo-500/10 hover:bg-indigo-500/20',
  },
  transition: {
    label: 'Transition Metal',
    badge: 'bg-blue-500/15 text-blue-700 dark:text-blue-300',
    tile: 'border-blue-500/30 bg-blue-500/10 hover:bg-blue-500/20',
  },
  lanthanide: {
    label: 'Lanthanide',
    badge: 'bg-violet-500/15 text-violet-700 dark:text-violet-300',
    tile: 'border-violet-500/30 bg-violet-500/10 hover:bg-violet-500/20',
  },
  actinide: {
    label: 'Actinide',
    badge: 'bg-fuchsia-500/15 text-fuchsia-700 dark:text-fuchsia-300',
    tile: 'border-fuchsia-500/30 bg-fuchsia-500/10 hover:bg-fuchsia-500/20',
  },
}
