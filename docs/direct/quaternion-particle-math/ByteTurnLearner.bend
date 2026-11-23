# Usage: ByteTurnLearner INPUT LABEL ... PROBE
# One online gradient step per labeled pair. The final byte is prediction only.
import Base

def radians(+cells: F32) -> F32:
  F32.mul(cells,F32.div(F32.pi(),128.0))

# Quaternion rotation about x, applied to the input particle's transverse heading.
# Read the continuous phase in byte cells; rounding happens only at the output.
def phase(input: U32, turn: F32) -> F32:
  +a = radians(U32.to_f32(input))
  +half = F32.div(radians(turn),2.0)
  +w = F32.cos(half)
  +x = F32.sin(half)
  +c = F32.sub(F32.mul(w,w),F32.mul(x,x))
  +s = F32.mul(2.0,F32.mul(w,x))
  y = F32.sub(F32.mul(c,F32.cos(a)),F32.mul(s,F32.sin(a)))
  z = F32.add(F32.mul(s,F32.cos(a)),F32.mul(c,F32.sin(a)))
  F32.mul(F32.atan2(z,y),F32.div(128.0,F32.pi()))

def wrap(+cells: F32) -> F32:
  F32.sub(cells,F32.mul(256.0,F32.floor(F32.div(F32.add(cells,128.0),256.0))))

def train(turn: F32, input: U32, label: U32) -> F32:
  +weight = turn
  error = wrap(F32.sub(U32.to_f32(label),phase(input,weight)))
  wrap(F32.add(weight,F32.mul(0.5,error)))

def predict(turn: F32, input: U32) -> U32:
  cells = F32.add(256.0,phase(input,turn))
  U32.mod(F32.to_u32(F32.floor(F32.add(cells,0.5))),256)

type Model is Data:
  Turn{value: F32}
  Invalid{}

def update(valid: Bool, turn: F32, input: U32, label: U32) -> Model:
  match valid:
    case True{}: Turn{train(turn,input,label)}
    case False{}: Invalid{}

def example(model: Model, input: Maybe<&2,U32>, label: Maybe<&2,U32>) -> Model:
  match model input label:
    case Turn{t} Some{+x} Some{+y}: update({U32.is_lt(x,256) && U32.is_lt(y,256) : Bool},t,x,y)
    case _ _ _: Invalid{}

def finish(valid: Bool, turn: F32, input: U32) -> IO(Unit):
  match valid:
    case True{}: IO.print(U32.show(predict(turn,input)))
    case False{}: IO.die(Unit,2,"expected a probe byte")

def probe(model: Model, input: Maybe<&2,U32>) -> IO(Unit):
  match model input:
    case Turn{t} Some{+x}: finish(U32.is_lt(x,256),t,x)
    case _ _: IO.die(Unit,2,"expected decimal bytes in 0..255")

def run(args: List<String>, model: Model) -> IO(Unit):
  match args:
    case Con{x,Con{y,rest}}: run(rest,example(model,U32.read(x),U32.read(y)))
    case Con{x,Nil{}}: probe(model,U32.read(x))
    case Nil{}: IO.die(Unit,2,"usage: ByteTurnLearner INPUT LABEL ... PROBE")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    run(args,Turn{0.0})
