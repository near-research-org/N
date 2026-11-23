import Std

namespace NProject

inductive Artifact where
  | macos
  | ios
  | iosSimulator
  | hypertui
  | web
  deriving DecidableEq

structure Pins where
  compilerSha256 : String
  leanVersion : String
  nixpkgsRev : String
  nixpkgsNarHash : String
  awsProviderVersion : String

structure Worker where
  system : String
  region : String
  instanceType : String
  rootGiB : Nat

structure Project where
  name : String
  application : String
  pins : Pins
  targets : List Artifact
  worker : Worker

private def bytes (text : String) : List UInt8 :=
  text.toByteArray.data.toList

private def digit (c : UInt8) : Bool :=
  decide (0x30 ≤ c ∧ c ≤ 0x39)

private def lower (c : UInt8) : Bool :=
  decide (0x61 ≤ c ∧ c ≤ 0x7A)

private def upper (c : UInt8) : Bool :=
  decide (0x41 ≤ c ∧ c ≤ 0x5A)

private def alphanumeric (c : UInt8) : Bool :=
  lower c || digit c

private def label (value : List UInt8) : Bool :=
  (value.head?.any alphanumeric) &&
    (value.getLast?.any alphanumeric) &&
    value.all (fun c => alphanumeric c || c == 0x2D)

private def validName (name : String) : Bool :=
  let value := bytes name
  decide (value.length ≤ 63) && label value

private def validApplication (application : String) : Bool :=
  let path := bytes application
  let components := path.splitOn 0x2F
  path.all (fun c => decide (32 ≤ c) && c != 0x7F && c != 0x5C && c != 0x3A) &&
    components.all (fun part => !part.isEmpty && part != [0x2E] && part != [0x2E, 0x2E]) &&
    components.getLast?.any (fun file =>
      decide (2 < file.length) && file.reverse.take 2 == [0x6E, 0x2E])

private def hexPin (length : Nat) (text : String) : Bool :=
  let value := bytes text
  (value.length == length) &&
    value.all (fun c => digit c || decide (0x61 ≤ c ∧ c ≤ 0x66))

private def decimal (value : List UInt8) : Bool :=
  !value.isEmpty && value.all digit && (value.head? != some 0x30 || value.length == 1)

private def version (value : List UInt8) : Bool :=
  match value.splitOn 0x2E with
  | [major, minor, patch] => decimal major && decimal minor && decimal patch
  | _ => false

private def validLeanVersion (text : String) : Bool :=
  let value := bytes text
  let toolchain := bytes "leanprover/lean4:v"
  (value.take toolchain.length == toolchain) && version (value.drop toolchain.length)

private def base64 (c : UInt8) : Bool :=
  alphanumeric c || upper c || c == 0x2B || c == 0x2F

private def validNarHash (text : String) : Bool :=
  let value := bytes text
  let payload := value.drop 7
  -- A 32-byte digest uses 43 Base64 digits and one padding character.
  -- Its last digit has two unused bits, which must both be zero.
  (value.take 7 == bytes "sha256-") && (payload.length == 44) &&
    (payload.take 42).all base64 &&
    ((payload.drop 42).head?.any (fun c => (bytes "AEIMQUYcgkosw048").contains c)) &&
    (payload.getLast? == some 0x3D)

def validPins (pins : Pins) : Bool :=
  hexPin 64 pins.compilerSha256 && validLeanVersion pins.leanVersion &&
    hexPin 40 pins.nixpkgsRev && validNarHash pins.nixpkgsNarHash &&
    version (bytes pins.awsProviderVersion)

-- These predicates check shape. AWS resolves supported regions and instance
-- architectures when provisioning the worker.
private def validRegion (region : String) : Bool :=
  let value := bytes region
  let parts := value.splitOn 0x2D
  match parts.reverse with
  | number :: location :: partition :: others =>
    decide (value.length ≤ 40) &&
      decimal number && number.head? != some 0x30 &&
      (location :: partition :: others).all (fun part => !part.isEmpty && part.all lower)
  | _ => false

private def validInstanceType (instanceType : String) : Bool :=
  let value := bytes instanceType
  match value.splitOn 0x2E with
  | [family, size] =>
    decide (value.length ≤ 32) && label family && label size &&
      family.head?.any lower && family.any digit
  | _ => false

def validWorker (worker : Worker) : Bool :=
  (worker.system == "x86_64-linux") && validRegion worker.region &&
    validInstanceType worker.instanceType && decide (8 ≤ worker.rootGiB ∧ worker.rootGiB ≤ 16384)

def validTargets (targets : List Artifact) : Bool :=
  !targets.isEmpty && decide targets.Nodup

def valid (project : Project) : Bool :=
  validName project.name && validApplication project.application &&
    validPins project.pins && validTargets project.targets && validWorker project.worker

theorem valid_targets (project : Project) (checked : valid project = true) :
    project.targets ≠ [] ∧ project.targets.Nodup := by
  simp only [valid, Bool.and_eq_true] at checked
  have targets := checked.1.2
  simp [validTargets, Bool.and_eq_true] at targets
  exact targets

theorem valid_worker_system (project : Project) (checked : valid project = true) :
    project.worker.system = "x86_64-linux" := by
  simp only [valid, Bool.and_eq_true] at checked
  have worker := checked.2
  simp only [validWorker, Bool.and_eq_true, beq_iff_eq] at worker
  exact worker.1.1.1

theorem valid_worker_disk (project : Project) (checked : valid project = true) :
    8 ≤ project.worker.rootGiB ∧ project.worker.rootGiB ≤ 16384 := by
  simp only [valid, Bool.and_eq_true] at checked
  have worker := checked.2
  simp only [validWorker, Bool.and_eq_true, decide_eq_true_eq] at worker
  exact worker.2

end NProject
