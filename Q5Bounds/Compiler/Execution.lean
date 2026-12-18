import Q5Bounds.Compiler.Instructions

/-! Probes and negative payloads at transported declarations. -/

namespace LaverWA0.MoveLive

/-- The arithmetic challenger descends through passive data until it
finds an actual procedure. A procedure receives either one canonical
argument or a canonical premise and a canonical continuation. -/
inductive Probe : Cell → Op → List Cell → Prop where
  | one {n p caps} : Probe (.fn n p caps) p (.arith :: caps)
  | two {n p caps} : Probe (.fn n p caps) p (.arith :: .arith :: caps)
  | fst {u v p xs} : Probe u p xs → Probe (.pair u v) p xs
  | snd {u v p xs} : Probe v p xs → Probe (.pair u v) p xs
  | left {u p xs} : Probe u p xs → Probe (.left u) p xs
  | right {u p xs} : Probe u p xs → Probe (.right u) p xs
  | witness {u p xs} : Probe u p xs → Probe (.witness u) p xs

def project : Op := .rawSmall 0 (.call 2 [0])

open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open Q5Bounds.FiniteTable (BinaryFamily)
open ScopeSupportFibres (Position)
open MoveEntryOwner (Obj Value Tuple Within env rename)
open MovePullFunding (Base)
open MoveEntryDecoder (VectorAt)
open MoveLiveNest (nested Handle Saved guardAt_nested)

variable {m V : Nat} {A : BinaryFamily} {Q : Obj m → Obj m → Prop} {s t u : Base m V}
    {p : Position m} {q : VectorAt m V} {F : Ctx} {D : Desc F} {σ : Tuple m F}
    {x : Obj m} {a b : Nat}

theorem nestedNegative (key : Handle A p q (formulaRank D) s a)
    (saved : Saved A p q (formulaRank D) u b) (guard : Within p x)
    (bad : Negative (payload D ((env A m F).act [a] σ) x)) :
    Negative (payload D ((env A m F).act [b] σ) x) := by
  have fixed (d : Nat) (crit : Q5Bounds.FiniteTable.signature m d = p.val) :
      verdict (payload D ((env A m F).act [d] σ) x) = verdict (payload D σ x) := by
    have h := verdict_map A [d] (payload D σ x)
    rwa [payload_map,guard.fix d crit.ge] at h
  unfold Negative at bad ⊢
  rw [fixed a key.crit] at bad
  rwa [fixed b saved.crit]

end LaverWA0.MoveLive
