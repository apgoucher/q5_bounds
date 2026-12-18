import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupBase
import Q5Bounds.Q5.Lower.Frontend.CodeAddSeedPair

/-! # One new ordered pair in the lookup graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get)
open DecoderLookup (orderedDepth entryDepth)
open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
open private Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {P : HF.Formula n}
  {g p v : Fin n}

open private Search.Reflection.Operation.Forward.Joint.insert
  from Q5Bounds.Q5.Lower.Frontend.CodeSearchPairAdjoin

theorem insertMap (f : Fin n → Fin m) :
    rename f (insertAt g p v) = insertAt (f g) (f p) (f v) := by
  simp only [insertAt,rename,Line.rename_and,Line.rename_or]
  rfl

theorem insertSize (g p v : Fin n) : depth (insertAt g p v) ≤ 12 := by
  simp only [insertAt,depth,depth_and,DecoderLookup.orDepth]
  decide

theorem openAdjoin (paid : Order.closed n adjoinF ∈ Γ) (g p : Fin n)
    (small : depth P ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ v, Pf Δ (insertAt (f g) (f p) v) 0 →
      Pf Δ (rename f P) d) : Pf Γ P (max 4 d + 48) := by
  let A := insertAt g.succ p.succ 0
  have q : Pf Γ (ex A) 4 := (Search.Reflection.Operation.Forward.Joint.insert paid g p).enlarge
    (by decide) le_rfl
  exact q.exE (q:=P) (body (Strong.bind Γ A) 0 (get List.mem_cons_self))
    (room (by rw [depth_ex]; exact Nat.add_le_add ((insertSize ..).trans (by decide : 12 ≤ 3997)) le_rfl))
    (room (small.trans (by decide)))

theorem extendGraph (paid : Order.closed n adjoinF ∈ Γ) (E : AddSeed.Env Γ) (g s a : Fin n)
    (small : depth P ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ p v, Pf Δ (ordered (f s) (f a) p) 0 →
      Pf Δ (insertAt (f g) p v) 0 → Pf Δ (rename f P) d) :
    Pf Γ P (d+10000) := by
  let A := ordered s.succ a.succ 0
  let Δ := A :: Γ.map (rename Fin.succ)
  have paid' : Order.closed (n+1) adjoinF ∈ Δ := .tail _ (List.mem_map_of_mem
    (f:=rename Fin.succ) paid)
  have q : Pf Γ (ex A) 228 := (AddSeed.makePairs E.pair s a).enlarge (by decide) le_rfl
  have t : Pf Δ (rename Fin.succ P) (max 4 d + 48) := by
    refine openAdjoin (d:=d) paid' g.succ 0 (by rw [depth_rename]; exact small) ?_
    intro m Θ f i v h
    have u : Pf Θ (rename f A) 0 := get (i _ List.mem_cons_self)
    unfold A at u
    rw [Order.renameOrdered] at u
    rw [Line.rename_comp]
    exact body (Force.comp (Strong.bind Γ A) i) (f 0) v u h
  have y : depth A ≤ 200 := (orderedDepth ..).le.trans (by decide)
  exact pad (q.exE (q:=P) t (room (by rw [depth_ex]; omega))
    (room (small.trans (by decide)))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
