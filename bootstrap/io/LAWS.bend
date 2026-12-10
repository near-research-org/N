import Base
import ./io.bend as I

law check_zero_sigma_skips:
  for +o: U32
  for +p: U32
  for +st: I.StreamStats
  {I.add_check(o, p, 0, st) == st : I.StreamStats}

law bool_pass_true_empty:
  {I.add_bool_pass(True{}, I.empty_stats()) == I.StreamStats{1, 1, 1, 1, 0} : I.StreamStats}

law bool_pass_false_empty:
  {I.add_bool_pass(False{}, I.empty_stats()) == I.StreamStats{1, 0, 0, 0, 0} : I.StreamStats}

law pow10_succ:
  for +n: Nat
  {I.pow10(1n+n) == (10 * I.pow10(n) : U32) : U32}

law nth_str_head:
  for +h: String
  for +t: List<&2, String>
  {I.nth_str(Con{h, t}, 0n) == Some{h} : Maybe<&2, String>}

law drop_first_cons:
  for +h: String
  for +t: List<&2, String>
  {I.drop_first(Con{h, t}) == t : List<&2, String>}

law area_law_gw150914:
  {I.check_area_growth(346, 300, 615) == True{} : Bool}

law area_law_rejects_decrease:
  {I.check_area_growth(346, 300, 400) == False{} : Bool}

law eval_empty_cc:
  {I.eval_cc("") == I.empty_stats() : I.StreamStats}

law eval_empty_sparc:
  {I.eval_sparc("") == I.empty_stats() : I.StreamStats}

law eval_unknown_stream_none:
  for src: String
  {I.eval_stream("unknown", src) == None{} : Maybe<&2, I.StreamStats>}

law parse_scaled_cc_sample:
  {I.parse_u32_scaled("74.91", 2n) == Some{7491} : Maybe<&2, U32>}

law parse_sci_planck_sample:
  {I.parse_sci_u32("1.47933552e+03") == Some{1479} : Maybe<&2, U32>}
