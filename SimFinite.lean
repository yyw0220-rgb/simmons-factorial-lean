import SimSmall
import SimCore
import SimRatio
import SimPart00
import SimPart01
import SimPart02
import SimPart03
import SimPart04
import SimPart05
import SimPart06
import SimPart07
import SimPart08
import SimPart09
import SimPart10
import SimPart11
import SimPart12
import SimPart13
import SimPart14
import SimPart15
import SimPart16
import SimPart17

namespace Simmons
theorem finite {n x k r : ℕ} {plus : Bool}
    (hn : 1 ≤ n) (hx : 2 ≤ x) (hr : 1 ≤ r) (hk : 2*r ≤ k)
    (he : Eqn n x k r plus) (ht : n < 32768) : Nine n x k r plus := by
  by_cases h : n < 128
  · exact small128 hn hx hr hk he h
  exfalso
  by_cases h0 : n < 10071
  · exact block_sound hn hx hr hk he (lo := 128) (by omega) h0 part00
  by_cases h1 : n < 13365
  · exact block_sound hn hx hr hk he (lo := 10071) (by omega) h1 part01
  by_cases h2 : n < 15770
  · exact block_sound hn hx hr hk he (lo := 13365) (by omega) h2 part02
  by_cases h3 : n < 17735
  · exact block_sound hn hx hr hk he (lo := 15770) (by omega) h3 part03
  by_cases h4 : n < 19426
  · exact block_sound hn hx hr hk he (lo := 17735) (by omega) h4 part04
  by_cases h5 : n < 20927
  · exact block_sound hn hx hr hk he (lo := 19426) (by omega) h5 part05
  by_cases h6 : n < 22286
  · exact block_sound hn hx hr hk he (lo := 20927) (by omega) h6 part06
  by_cases h7 : n < 23534
  · exact block_sound hn hx hr hk he (lo := 22286) (by omega) h7 part07
  by_cases h8 : n < 24693
  · exact block_sound hn hx hr hk he (lo := 23534) (by omega) h8 part08
  by_cases h9 : n < 25778
  · exact block_sound hn hx hr hk he (lo := 24693) (by omega) h9 part09
  by_cases h10 : n < 26801
  · exact block_sound hn hx hr hk he (lo := 25778) (by omega) h10 part10
  by_cases h11 : n < 27770
  · exact block_sound hn hx hr hk he (lo := 26801) (by omega) h11 part11
  by_cases h12 : n < 28692
  · exact block_sound hn hx hr hk he (lo := 27770) (by omega) h12 part12
  by_cases h13 : n < 29573
  · exact block_sound hn hx hr hk he (lo := 28692) (by omega) h13 part13
  by_cases h14 : n < 30418
  · exact block_sound hn hx hr hk he (lo := 29573) (by omega) h14 part14
  by_cases h15 : n < 31230
  · exact block_sound hn hx hr hk he (lo := 30418) (by omega) h15 part15
  by_cases h16 : n < 32012
  · exact block_sound hn hx hr hk he (lo := 31230) (by omega) h16 part16
  exact block_sound hn hx hr hk he (lo := 32012) (by omega) ht part17

#print axioms finite
end Simmons
