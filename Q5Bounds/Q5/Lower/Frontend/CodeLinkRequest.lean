import Q5Bounds.Q5.Lower.Frontend.CodeLinkSupply

/-! # The eleven guarded names needed from the graph -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open RawAccessibleNames (guard)
open Source (Deduction)
open Line (read)
open Line.Ground (atNames inductionF invariantF)
open SetArithmetic (two three)
open VonNeumannArithmetic (entry)

private theorem applyBlock {p q : Form Env} (hp : formulaRank p ≤ 2^255)
    (hq : formulaRank q ≤ 2^255)
    (produce : Deduction start (guardedEx base 11 p) (2^256) (2^256-1))
    (useBlock : Deduction (guardedEx base 11 p :: start)
      (Telescope.witnesses base fields q) (2^256) 288) :
    Deduction start (Telescope.witnesses base fields q) (2^256) (2^256) := by
  have l := (ranks (F:=base) 11 p).1
  have r : formulaRank (Telescope.witnesses base fields q) ≤ 2^255 :=
    (ranks (F:=base) 11 q).2.le.trans hq
  have w : formulaRank (guardedEx base 11 p) ≤ 2^255 + 88 :=
    l.trans (Nat.add_le_add_right (max_le (by decide) hp) _)
  apply (produce.cut useBlock).enlarge
  · rw [formulaRank]
    omega
  · decide

private theorem unpack (a b i j s t c p q : Form Env)
    (hp : p = bare a b i j s t c)
    (hq : q = full a b i j s t c (guard (field 0)) (guard (field 8))
      (guard (field 9)) (guard (field 10))) (bound : formulaRank q ≤ 2^255)
    (produce : Deduction start (guardedEx base 11 p) (2^256) (2^256-1)) :
    Deduction start (Telescope.witnesses base fields q) (2^256) (2^256) := by
  subst p q
  exact applyBlock (bareRank bound) bound produce (install a b i j s t c _ rfl bound)

private def memAt (a b : Raw Env) := read (.mem 0 1) (two a b)
private def edgeAt := read (entry 0 1 2) (three (η 2) (η 0) (η 0))
private def inside (x : Fin 11) := memAt (field x) (field 3)
private def lawAt := (atNames (inductionF (invariantF Line.acceptable)) fixed).conj
  (attached links)

/-- The guards come from the set quantifiers themselves. The assertion
under the binders uses only the eleven tests of `Ready`, with their order
and the input name fixed by the same tuple of witnesses. -/
def testsAt := bare (memAt (η 0) (η 1)) edgeAt (inside 8) (inside 9) (inside 10)
  lawAt (check Line.acceptable)

def witnesses := guardedEx base 11 testsAt

theorem toRequest (produce : Deduction start witnesses (2^256) (2^256-1)) :
    Deduction start (request Line.acceptable (laws (attached links))) (2^256) (2^256) :=
  unpack (memAt (η 0) (η 1)) edgeAt (inside 8) (inside 9) (inside 10)
    lawAt (check Line.acceptable) testsAt (packet Line.acceptable (laws (attached links)))
    rfl rfl (packetRank255 cap255) produce

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
