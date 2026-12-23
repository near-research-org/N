import Lean
import Compiler

/-! Runtime emitter for N (`nRuntime`).
Keeps `N/Compiler.lean` pure (verified carrier types, `step`, `combine`, `verify`)
while binding compiled carriers to verified `ComputerScience` host constructs:
`QByte` (`ψ⁸` bit-level balanced trit representation), `SSD` (file stream I/O),
and `MacMini` / `GPU` (Apple Silicon Metal dispatch over arbitrary state arrays). -/

open Lean

namespace Runtime

private def lines (ss : List String) := String.intercalate "\n" ss ++ "\n"

private def lookup {α β : Type} [BEq α] (entries : Array (α × β)) (key : α) : Option β :=
  (entries.find? (·.1 == key)).map Prod.snd

private def member (f : Sugarizer.FieldInfo) := "f_" ++
  (f.label.foldl (fun s c =>
    if c.isAlphanum then s.push c
    else if c == '̄' then s ++ "_bar_"
    else s ++ s!"_u{c.toNat}_") "")

private def isAxis (p : Native.Program) (owner : Name) : Bool :=
  (lookup p.axes owner).isSome

private def isProduct (p : Native.Program) (owner : Name) : Bool :=
  (lookup p.products owner).isSome

private def isPrimitiveLeaf (p : Native.Program) (fs : Array Sugarizer.FieldInfo) : Bool :=
  !fs.isEmpty && fs.all fun f => isAxis p f.owner

private def oscillator (p : Native.Program) (fs : Array Sugarizer.FieldInfo) :=
  fs.size == 2 && fs.all fun f => (lookup p.axes f.owner).any fun vs =>
    vs.size == 1 || vs.size == 3 || vs.size == 4

private def movingIndex (fs : Array Sugarizer.FieldInfo) : Nat :=
  if fs.size >= 2 && fs[0]!.pin.isSome && fs[1]!.pin.isNone then 1 else 0

/-- Bit-level `QByte` (`ψ⁸`) serializer/deserializer: maps each physical byte bit
`0..7` directly to balanced trit `(-1, +1)` across the carrier's ternary axes,
matching `ComputerScience.DataStructures.QByte` with zero invented scaling. -/
private def emitQByteBitCodec (p : Native.Program) (owner : Name)
    (fs : Array Sugarizer.FieldInfo) (stepped : Bool) : String := Id.run do
  let t := Native.ctype owner
  let mut dec := s!"void {t}_load_bits({t} *s, const uint8_t *buf, size_t nbytes, size_t *bit_pos) " ++ "{\n"
  let mut enc := s!"void {t}_store_bits(const {t} *s, uint8_t *buf, size_t nbytes, size_t *bit_pos) " ++ "{\n"
  for f in fs do
    let x := member f
    let ft := Native.ctype f.owner
    if isProduct p f.owner then
      dec := dec ++ s!"    {ft}_load_bits(&s->{x}, buf, nbytes, bit_pos);\n"
      enc := enc ++ s!"    {ft}_store_bits(&s->{x}, buf, nbytes, bit_pos);\n"
    else
      let sz := (lookup p.axes f.owner).map (·.size) |>.getD 0
      if f.pin.isNone && sz > 1 then
        dec := dec ++ "    if ((*bit_pos >> 3) < nbytes) {\n"
        dec := dec ++ "        uint8_t bit = (buf[*bit_pos >> 3] >> (*bit_pos & 7)) & 1u;\n"
        dec := dec ++ "        (*bit_pos)++;\n"
        if sz == 3 then
          dec := dec ++ s!"        s->{x} = ({ft})(bit ? +1 : -1);\n"
        else
          dec := dec ++ s!"        s->{x} = ({ft})(bit % {sz});\n"
        dec := dec ++ "    }\n"
        enc := enc ++ "    if ((*bit_pos >> 3) < nbytes) {\n"
        if sz == 3 then
          enc := enc ++ s!"        if ((int)s->{x} > 0) buf[*bit_pos >> 3] |= (uint8_t)(1u << (*bit_pos & 7));\n"
        else
          enc := enc ++ s!"        if ((int)s->{x} & 1) buf[*bit_pos >> 3] |= (uint8_t)(1u << (*bit_pos & 7));\n"
        enc := enc ++ "        (*bit_pos)++;\n"
        enc := enc ++ "    }\n"
      if stepped && !isPrimitiveLeaf p fs then
        dec := dec ++ s!"    s->{x}_phase = (int)s->{x} > 0 ? 0 : ((int)s->{x} < 0 ? 2 : 1);\n"
  if stepped && oscillator p fs then
    let i := movingIndex fs
    let f := fs[i]!
    let sz := (lookup p.axes f.owner).map (·.size) |>.getD 0
    if sz == 3 then
      dec := dec ++ s!"    s->phase = (int)s->{member f} > 0 ? 0 : ((int)s->{member f} < 0 ? 2 : 1);\n"
    else if sz == 4 then
      dec := dec ++ s!"    s->phase = (uint8_t)s->{member f};\n"
  else if stepped && isPrimitiveLeaf p fs then
    for f in fs, idx in [:fs.size] do
      let sz := (lookup p.axes f.owner).map (·.size) |>.getD 0
      if sz == 3 then
        dec := dec ++ s!"    s->phase[{idx}] = (int)s->{member f} > 0 ? 0 : ((int)s->{member f} < 0 ? 2 : 1);\n"
      else if sz == 4 then
        dec := dec ++ s!"    s->phase[{idx}] = (uint8_t)s->{member f};\n"
  dec := dec ++ "    (void)s; (void)buf; (void)nbytes; (void)bit_pos;\n}\n\n"
  enc := enc ++ "    (void)s; (void)buf; (void)nbytes; (void)bit_pos;\n}\n\n"
  return dec ++ enc

private def collectMoving (p : Native.Program) : NameSet := Id.run do
  let mut moving : NameSet := {}
  for o in p.orbits do moving := moving.insert o.owner
  for (owner, fs) in p.products.reverse do
    if moving.contains owner && !isPrimitiveLeaf p fs then
      for f in fs do
        if isProduct p f.owner then
          moving := moving.insert f.owner
  return moving

private def primaryOwner (p : Native.Program) : IO Name := do
  let idx? := (p.orbits.findIdx? fun o => o.halts.isEmpty) <|> (if p.orbits.isEmpty then none else some 0)
  let some po := idx?.bind fun i => p.orbits[i]?
    | throw <| IO.userError "no verified orbits found in target module(s)"
  return po.owner

/-- Emit a self-contained C runtime executable binding compiled N carriers to
`QByte` bit streams and an arbitrary-size coupled array of carrier states. -/
def emitHostC (p : Native.Program) : IO String := do
  let core ← Native.emit p
  let root ← primaryOwner p
  let rt := Native.ctype root
  let moving := collectMoving p
  let mut codecs := ""
  for (owner, fs) in p.products do
    codecs := codecs ++ emitQByteBitCodec p owner fs (moving.contains owner)
  let hostMain := lines [
    "/* N Host Runtime (--host c): QByte bit-stream I/O + N-lane coupled carrier array. */",
    "#include <stdlib.h>",
    "",
    "int main(int argc, char **argv) {",
    "    if (!n_verify_all()) return 1;",
    "    if (argc < 4 || strcmp(argv[1], \"--run\") != 0) return 0;",
    "    FILE *fin = strcmp(argv[2], \"-\") == 0 ? stdin : fopen(argv[2], \"rb\");",
    "    FILE *fout = strcmp(argv[3], \"-\") == 0 ? stdout : fopen(argv[3], \"wb\");",
    "    if (!fin || !fout) { perror(\"open\"); return 1; }",
    "    size_t lanes = (argc >= 5) ? (size_t)strtoull(argv[4], NULL, 10) : 64;",
    "    if (lanes == 0) lanes = 1;",
    s!"    {rt} seed = n_primary_init();",
    s!"    {rt} *cur = ({rt} *)malloc(lanes * sizeof seed);",
    s!"    {rt} *nxt = ({rt} *)malloc(lanes * sizeof seed);",
    "    if (!cur || !nxt) { perror(\"malloc\"); return 1; }",
    "    for (size_t i = 0; i < lanes; ++i) {",
    s!"        {rt} s = seed;",
    s!"        for (size_t k = 0; k < (i & 3u); ++k) s = {rt}_step(s);",
    "        cur[i] = s;",
    "    }",
    "    size_t cap = sizeof seed > 4096 ? sizeof seed * 2 : 4096;",
    "    uint8_t *in_buf = (uint8_t *)malloc(cap);",
    "    uint8_t *out_buf = (uint8_t *)malloc(cap);",
    "    if (!in_buf || !out_buf) { perror(\"malloc\"); return 1; }",
    "    size_t nread;",
    "    while ((nread = fread(in_buf, 1, cap, fin)) > 0) {",
    "        memset(out_buf, 0, cap);",
    "        size_t in_bit = 0, out_bit = 0;",
    "        while ((in_bit >> 3) < nread) {",
    s!"            {rt} obs = seed;",
    "            size_t before = in_bit;",
    s!"            {rt}_load_bits(&obs, in_buf, nread, &in_bit);",
    "            if (in_bit == before) break;",
    s!"            nxt[0] = {rt}_combine({rt}_step(cur[0]), obs);",
    "            for (size_t i = 1; i < lanes; ++i) {",
    s!"                nxt[i] = {rt}_combine({rt}_step(cur[i]), cur[i - 1]);",
    "            }",
    s!"            {rt} consensus = nxt[0];",
    "            for (size_t i = 1; i < lanes; ++i) {",
    s!"                consensus = {rt}_combine(consensus, nxt[i]);",
    "            }",
    s!"            if (!{rt}_valid(consensus, false)) return 2;",
    s!"            {rt}_store_bits(&consensus, out_buf, cap, &out_bit);",
    s!"            {rt} *tmp = cur; cur = nxt; nxt = tmp;",
    "            if (((out_bit + 7) >> 3) + sizeof seed > cap) {",
    "                size_t flush_bytes = (out_bit + 7) >> 3;",
    "                fwrite(out_buf, 1, flush_bytes, fout);",
    "                memset(out_buf, 0, cap);",
    "                out_bit = 0;",
    "            }",
    "        }",
    "        if (out_bit > 0) fwrite(out_buf, 1, (out_bit + 7) >> 3, fout);",
    "    }",
    "    free(in_buf); free(out_buf); free(cur); free(nxt);",
    "    if (fin != stdin) fclose(fin);",
    "    if (fout != stdout) fclose(fout);",
    "    return 0;",
    "}"]
  return "#define N_NO_MAIN 1\n" ++ core ++ "\n" ++ codecs ++ hostMain

private def cStringEscape (s : String) : String :=
  let body := s.foldl (fun acc c =>
    if c == '"' || c == '\\' then (acc.push '\\').push c
    else if c == '\n' then acc ++ "\\n"
    else if c == '\r' then acc
    else acc.push c) ""
  "\"" ++ body ++ "\""

private def emitMetalStringLiteral (src : String) : String :=
  let ls := src.splitOn "\n"
  String.intercalate "\n" (ls.map fun l => "    " ++ cStringEscape (l ++ "\n"))

/-- Emit a self-contained macOS Apple Silicon Metal runtime (`.m`, Objective-C + C11)
compiling directly with `clang -O2 -fobjc-arc -framework Metal -framework Foundation`.
Runs `n_verify` and the N-lane coupled ring directly on the M4 GPU over unified memory. -/
def emitHostMacMini (p : Native.Program) : IO String := do
  let metalSrc ← Native.emitMetal p
  let coreC ← Native.emit p
  let root ← primaryOwner p
  let rt := Native.ctype root
  let moving := collectMoving p
  let mut codecs := ""
  for (owner, fs) in p.products do
    codecs := codecs ++ emitQByteBitCodec p owner fs (moving.contains owner)
  let orbitCount := max 1 p.orbits.size
  let mm := lines [
    "/* Generated by nRuntime (--host macmini) from kernel-checked N declarations. */",
    "#import <Foundation/Foundation.h>",
    "#import <Metal/Metal.h>",
    "#include <stdint.h>",
    "#include <stdio.h>",
    "#include <stdlib.h>",
    "#include <string.h>",
    "",
    "#define N_NO_MAIN 1",
    coreC,
    codecs,
    "static const char N_METAL_SOURCE[] =",
    emitMetalStringLiteral metalSrc ++ ";",
    "",
    "int main(int argc, char **argv) {",
    "    @autoreleasepool {",
    "        if (!n_verify_all()) return 1;",
    "        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();",
    "        if (!dev) { fprintf(stderr, \"No Metal GPU device available\\n\"); return 1; }",
    "        NSError *err = nil;",
    "        NSString *src = [NSString stringWithUTF8String:N_METAL_SOURCE];",
    "        id<MTLLibrary> lib = [dev newLibraryWithSource:src options:nil error:&err];",
    "        if (!lib) { fprintf(stderr, \"Metal compile error: %s\\n\", [[err localizedDescription] UTF8String]); return 1; }",
    "        id<MTLCommandQueue> queue = [dev newCommandQueue];",
    "        id<MTLFunction> fnVerify = [lib newFunctionWithName:@\"n_verify\"];",
    "        id<MTLComputePipelineState> psoVerify = [dev newComputePipelineStateWithFunction:fnVerify error:&err];",
    "        if (!psoVerify) { fprintf(stderr, \"PSO error: %s\\n\", [[err localizedDescription] UTF8String]); return 1; }",
    s!"        uint32_t verifyThreads = {orbitCount}u;",
    "        uint32_t verifyCycles = 16u;",
    "        id<MTLBuffer> resBuf = [dev newBufferWithLength:verifyThreads * sizeof(uint32_t) options:MTLResourceStorageModeShared];",
    "        {",
    "            id<MTLCommandBuffer> cb = [queue commandBuffer];",
    "            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];",
    "            [enc setComputePipelineState:psoVerify];",
    "            [enc setBuffer:resBuf offset:0 atIndex:0];",
    "            [enc setBytes:&verifyCycles length:sizeof(uint32_t) atIndex:1];",
    "            MTLSize grid = MTLSizeMake(verifyThreads, 1, 1);",
    "            MTLSize tg = MTLSizeMake(verifyThreads < 64 ? verifyThreads : 64, 1, 1);",
    "            [enc dispatchThreads:grid threadsPerThreadgroup:tg];",
    "            [enc endEncoding];",
    "            [cb commit];",
    "            [cb waitUntilCompleted];",
    "        }",
    "        uint32_t *res = (uint32_t *)[resBuf contents];",
    "        for (uint32_t i = 0; i < verifyThreads; ++i) {",
    "            if (res[i] != 1u) { fprintf(stderr, \"GPU verify failed on orbit %u\\n\", i); return 1; }",
    "        }",
    "        if (argc < 4 || strcmp(argv[1], \"--run\") != 0) {",
    "            printf(\"GPU PASS (%s, %u orbits verified)\\n\", [[dev name] UTF8String], verifyThreads);",
    "            return 0;",
    "        }",
    "        FILE *fin = strcmp(argv[2], \"-\") == 0 ? stdin : fopen(argv[2], \"rb\");",
    "        FILE *fout = strcmp(argv[3], \"-\") == 0 ? stdout : fopen(argv[3], \"wb\");",
    "        if (!fin || !fout) { perror(\"open\"); return 1; }",
    "        uint32_t lanes = (argc >= 5) ? (uint32_t)strtoul(argv[4], NULL, 10) : 256u;",
    "        if (lanes == 0u) lanes = 1u;",
    s!"        id<MTLFunction> fnInit = [lib newFunctionWithName:@\"{rt}_init_array\"];",
    s!"        id<MTLFunction> fnRing = [lib newFunctionWithName:@\"{rt}_step_combine_ring\"];",
    "        id<MTLComputePipelineState> psoInit = [dev newComputePipelineStateWithFunction:fnInit error:&err];",
    "        id<MTLComputePipelineState> psoRing = [dev newComputePipelineStateWithFunction:fnRing error:&err];",
    "        if (!psoInit || !psoRing) { fprintf(stderr, \"GPU kernel missing\\n\"); return 1; }",
    s!"        {rt} seed = n_primary_init();",
    s!"        id<MTLBuffer> bufA = [dev newBufferWithLength:lanes * sizeof({rt}) options:MTLResourceStorageModeShared];",
    s!"        id<MTLBuffer> bufB = [dev newBufferWithLength:lanes * sizeof({rt}) options:MTLResourceStorageModeShared];",
    s!"        id<MTLBuffer> bufObs = [dev newBufferWithLength:sizeof({rt}) options:MTLResourceStorageModeShared];",
    "        NSUInteger tgW = psoRing.maxTotalThreadsPerThreadgroup;",
    "        if (tgW > lanes) tgW = lanes;",
    "        MTLSize grid = MTLSizeMake(lanes, 1, 1);",
    "        MTLSize tg = MTLSizeMake(tgW, 1, 1);",
    "        {",
    "            id<MTLCommandBuffer> cb = [queue commandBuffer];",
    "            id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];",
    "            [enc setComputePipelineState:psoInit];",
    "            [enc setBuffer:bufA offset:0 atIndex:0];",
    s!"            [enc setBytes:&seed length:sizeof({rt}) atIndex:1];",
    "            [enc setBytes:&lanes length:sizeof(uint32_t) atIndex:2];",
    "            [enc dispatchThreads:grid threadsPerThreadgroup:tg];",
    "            [enc endEncoding];",
    "            [cb commit];",
    "            [cb waitUntilCompleted];",
    "        }",
    s!"        size_t cap = sizeof({rt}) > 4096 ? sizeof({rt}) * 2 : 4096;",
    "        uint8_t *in_buf = (uint8_t *)malloc(cap);",
    "        uint8_t *out_buf = (uint8_t *)malloc(cap);",
    "        if (!in_buf || !out_buf) { perror(\"malloc\"); return 1; }",
    "        id<MTLBuffer> curBuf = bufA;",
    "        id<MTLBuffer> nxtBuf = bufB;",
    "        size_t nread;",
    "        while ((nread = fread(in_buf, 1, cap, fin)) > 0) {",
    "            memset(out_buf, 0, cap);",
    "            size_t in_bit = 0, out_bit = 0;",
    "            while ((in_bit >> 3) < nread) {",
    s!"                {rt} obs = seed;",
    "                size_t before = in_bit;",
    s!"                {rt}_load_bits(&obs, in_buf, nread, &in_bit);",
    "                if (in_bit == before) break;",
    s!"                memcpy([bufObs contents], &obs, sizeof({rt}));",
    "                id<MTLCommandBuffer> cb = [queue commandBuffer];",
    "                id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];",
    "                [enc setComputePipelineState:psoRing];",
    "                [enc setBuffer:curBuf offset:0 atIndex:0];",
    "                [enc setBuffer:nxtBuf offset:0 atIndex:1];",
    "                [enc setBuffer:bufObs offset:0 atIndex:2];",
    "                [enc setBytes:&lanes length:sizeof(uint32_t) atIndex:3];",
    "                [enc dispatchThreads:grid threadsPerThreadgroup:tg];",
    "                [enc endEncoding];",
    "                [cb commit];",
    "                [cb waitUntilCompleted];",
    s!"                const {rt} *outArr = (const {rt} *)[nxtBuf contents];",
    s!"                {rt} consensus = outArr[0];",
    "                for (uint32_t i = 1; i < lanes; ++i) {",
    s!"                    consensus = {rt}_combine(consensus, outArr[i]);",
    "                }",
    s!"                if (!{rt}_valid(consensus, false)) return 2;",
    s!"                {rt}_store_bits(&consensus, out_buf, cap, &out_bit);",
    "                id<MTLBuffer> tmp = curBuf; curBuf = nxtBuf; nxtBuf = tmp;",
    s!"                if (((out_bit + 7) >> 3) + sizeof({rt}) > cap) " ++ "{",
    "                    size_t flush_bytes = (out_bit + 7) >> 3;",
    "                    fwrite(out_buf, 1, flush_bytes, fout);",
    "                    memset(out_buf, 0, cap);",
    "                    out_bit = 0;",
    "                }",
    "            }",
    "            if (out_bit > 0) fwrite(out_buf, 1, (out_bit + 7) >> 3, fout);",
    "        }",
    "        free(in_buf); free(out_buf);",
    "        if (fin != stdin) fclose(fin);",
    "        if (fout != stdout) fclose(fout);",
    "        return 0;",
    "    }",
    "}"]
  return mm

end Runtime

private def parseRuntimeArgs (args : List String) : IO (Array Name × String × String) := do
  let mut mods : Array Name := #[]
  let mut host := "macmini"
  let mut outPath : Option String := none
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--host" :: h :: tl =>
      host := h
      rest := tl
    | "--out" :: p :: tl =>
      outPath := some p
      rest := tl
    | flag :: _ =>
      if flag.startsWith "-" then
        throw <| IO.userError s!"unknown flag `{flag}`; usage: nRuntime MODULE [MODULE ...] [--host macmini|c] --out FILE"
      mods := mods.push flag.toName
      rest := rest.tail!
    | [] => break
  let some path := outPath
    | throw <| IO.userError "usage: nRuntime MODULE [MODULE ...] [--host macmini|c] --out FILE"
  if mods.isEmpty then
    throw <| IO.userError "usage: nRuntime MODULE [MODULE ...] [--host macmini|c] --out FILE"
  return (mods, host, path)

/-- Emit a self-contained host runtime executable source (`--host macmini` for Apple Silicon Metal GPU,
or `--host c` for portable CPU) using `nCompile`'s pure compiled carriers and `QByte` bit-stream I/O. -/
def main (args : List String) : IO Unit := do
  let (mods, host, path) ← parseRuntimeArgs args
  let p ← Native.load mods
  match host with
  | "macmini" | "macos" | "metal" => IO.FS.writeFile path (← Runtime.emitHostMacMini p)
  | "c" | "cpu" => IO.FS.writeFile path (← Runtime.emitHostC p)
  | _ => throw <| IO.userError s!"unsupported host `{host}`; expected `macmini` or `c`"
