import test from 'node:test'
import { opticalOrbit } from '../renderer/src/photon.ts'
import assert from 'node:assert/strict'
import {
  energyLevel, energyFromLevel, rateTurn, rateFromTurn, directionTurns, setDirectionTurn,
  formatTurn, readTurn,
} from '../renderer/src/photon-angles.ts'

function close(actual: number,expected: number) {
  assert.ok(Math.abs(actual-expected) < 1e-12, `Expected ${expected}, got ${actual}`)
}

test('natural log energy is zero at one Planck energy and increases by one for a factor of e', () => {
  for (const [level,E] of [[-1,1/Math.E], [0,1], [1,Math.E], [Math.LN2,2]]) {
    close(energyLevel(E),level)
    close(energyFromLevel(level),E)
  }
  close(energyFromLevel(energyLevel(1)),1)
  close(energyLevel(5),energyLevel(2.5)+Math.LN2)
  assert.equal(energyLevel(1),0)
  close(energyLevel(Math.PI/2),0.4515827052894548)
})

test('rate angles preserve forward and reverse speeds and stop exactly at a quarter turn', () => {
  for (const [rate,turn] of [[1,0],[.5,1/6],[0,1/4],[-.5,1/3],[-1,1/2]]) {
    close(rateTurn(rate),turn)
    close(rateFromTurn(turn),rate)
  }
  assert.equal(rateFromTurn(1/4),0)
})

test('direction angles retain the default signs and ignore uniform scaling', () => {
  for (const vector of [[-1,0,-1],[-2,0,-2]]) {
    const [x,y,z] = directionTurns(vector)
    close(x,3/8)
    close(y,1/4)
    close(z,3/8)
  }
})

test('editing a tilted direction preserves length and the ratio of the other components', () => {
  // The vector has length 13. Its other two components have ratio −3/4.
  for (const [axis,vector] of [[0,[-12,3,-4]],[1,[-4,-12,3]],[2,[3,-4,-12]]] satisfies [number,number[]][]) {
    const next = setDirectionTurn(vector,axis,1/6)
    close(next[axis],13/2)
    close(next[(axis+1)%3],13*Math.sqrt(3)/2*3/5)
    close(next[(axis+2)%3],-13*Math.sqrt(3)/2*4/5)
    close(Math.hypot(...next),13)
    close(directionTurns(next)[axis],1/6)
  }
})

test('an axis-aligned preparation can tilt or reverse without losing length', () => {
  for (const [turn,y] of [[0,5],[1/4,0],[1/2,-5]]) {
    const next = setDirectionTurn([0,-5,0],1,turn)
    close(Math.hypot(...next),5)
    close(next[1],y)
    close(directionTurns(next)[1],turn)
  }
})

test('angle inputs and outputs use degrees with an optional degree sign', () => {
  for (const raw of ['45','45°',' 45.0 ° ']) close(readTurn(raw),.125)
  for (const raw of ['-1','tau','π/4','181','1/0','','°','45°°']) assert.ok(Number.isNaN(readTurn(raw)))
  assert.deepEqual([0,3/8,1/4,1/2].map(formatTurn),['0°','135°','90°','180°'])
  close(readTurn("0.25"),.25/360)
  for (let i=0;i<=500;i++) {
    const angle = i/1000
    close(readTurn(formatTurn(angle)),angle)
  }
})

test('angle cosines and log energy reconstruct the visible arrow at either hand', () => {
  for (const hand of [-1,1]) for (const level of [-1,0,1]) {
    const energy = energyFromLevel(level)
    const orbit = opticalOrbit([1,2,0],hand)
    for (const time of [-.5,0,.25,1]) {
      const turns = directionTurns(orbit(energy*time))
      const xyz = turns.map(turn => Math.cos(2*Math.PI*turn))
      close(Math.hypot(...xyz),1)
      const phase = -hand*Math.exp(level)*time
      const v = [Math.cos(phase),2,Math.sin(phase)]
      xyz.forEach((x,i) => close(energy*x,energy*v[i]/Math.sqrt(5)))
    }
  }
})
