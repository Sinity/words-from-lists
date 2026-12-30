import Races30.FourBase
import Races30.Forced
import Races30.Finite
namespace Races.Cert
set_option maxHeartbeats 1600000
lemma cases4 (a : Pattern 4) : a = p0123 ∨ a = p0132 ∨ a = p0213 ∨ a = p0231 ∨ a = p0312 ∨ a = p0321 ∨ a = p1023 ∨ a = p1032 ∨ a = p1203 ∨ a = p1230 ∨ a = p1302 ∨ a = p1320 ∨ a = p2013 ∨ a = p2031 ∨ a = p2103 ∨ a = p2130 ∨ a = p2301 ∨ a = p2310 ∨ a = p3012 ∨ a = p3021 ∨ a = p3102 ∨ a = p3120 ∨ a = p3201 ∨ a = p3210 := by
  have H := mem_allPerms a
  change a ∈ [p0123,p0132,p0213,p0231,p0312,p0321,p1023,p1032,p1203,p1230,p1302,p1320,p2013,p2031,p2103,p2130,p2301,p2310,p3012,p3021,p3102,p3120,p3201,p3210] at H
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using H
end Races.Cert
