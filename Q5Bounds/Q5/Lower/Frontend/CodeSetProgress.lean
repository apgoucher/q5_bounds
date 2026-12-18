import Q5Bounds.Q5.Lower.Frontend.CodeSetSupply
import Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
import Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareData

/-! # Forcing the progress field of the verifier

The five free names occupy slots four through eight. Four come from
the data conjunction and the fifth is the supplied proof row.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename)
open GraphKit (depth)
open Line.Ground (progressiveF invariantF)
open private Prepare.Paid Prepare.Paid.mk Prepare.Paid.split Prepare.Paid.pf
  from Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareData
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

def progressSite : Site 12 := ⟨1,2,3⟩

def progressSlots : Fin 5 → Fin 12 :=
  Link.fixedFields Fin.castSucc ∘ Restricted.slots

private theorem writeTest (φ : HF.Formula 5) :
    rename (Link.fixedFields Fin.castSucc) (Restricted.test atomic φ) =
      tr progressSite 0 progressSlots φ := by
  rw [Restricted.test,Line.Ground.renameTranslate]
  rfl

theorem progressEq :
    progressF = tr progressSite 0 progressSlots (progressiveF (invariantF Line.acceptable)) :=
  writeTest _

private theorem projected {Γ : List (HF.Formula 12)} {o x : HF.Formula 12}
    (h : depth (andF o (andF x Prepare.fixedNames)) ≤ 760)
    (data : Pf Γ (andF o (andF x Prepare.fixedNames)) 0)
    (extra : Pf Γ (.mem 8 3) T) :
    Pf Γ o 24 ∧ ∀ i, Pf Γ (named progressSite (progressSlots i)) T := by
  have row := Prepare.Paid.mk data
    ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) 24).trans (by decide))
  obtain ⟨ord,t⟩ := Prepare.Paid.split row
  obtain ⟨_,t⟩ := Prepare.Paid.split t
  obtain ⟨a,t⟩ := Prepare.Paid.split t
  obtain ⟨b,t⟩ := Prepare.Paid.split t
  obtain ⟨c,d⟩ := Prepare.Paid.split t
  refine ⟨Prepare.Paid.pf ord,?_⟩
  intro i
  repeat' first | exact Fin.elim0 i | refine Fin.cases ?_ ?_ i <;> clear i <;> try intro i
  · exact pad (Prepare.Paid.pf a) (by decide)
  · exact pad (Prepare.Paid.pf b) (by decide)
  · exact pad (Prepare.Paid.pf c) (by decide)
  · exact pad (Prepare.Paid.pf d) (by decide)
  · exact extra

theorem progressData (Ω : List (HF.Formula 1)) :
    Pf (common ++ raised Ω) Prepare.site 24 ∧
    Pf (common ++ raised Ω) (valid progressSite 0) T ∧
    ∀ i, Pf (common ++ raised Ω) (named progressSite (progressSlots i)) T := by
  have row : Pf (common ++ raised Ω) Link.dataF 0 :=
    get (List.mem_append.mpr (.inl List.mem_cons_self))
  have extra : Pf (common ++ raised Ω) (.mem 8 3) T :=
    get (List.mem_append.mpr (.inl (.tail _ (.tail _ List.mem_cons_self))))
  have t := projected (o := Prepare.site) (x := Prepare.checked) Link.data_depth row extra
  exact ⟨t.1,get (List.mem_append.mpr (.inl (.tail _ List.mem_cons_self))),t.2⟩

variable {Ω : List (HF.Formula 1)} {Ξ : List (HF.Formula 5)}
    {Γ : List (HF.Formula 12)}

private theorem derive (logic : Logic) (laws : Laws Γ progressSite)
    (inc : ∀ u ∈ common ++ raised Ω, u ∈ Γ)
    (a : Deriv Ξ (progressiveF (invariantF Line.acceptable)) (4*2^246) (2^247))
    (hyps : ∀ u ∈ Ξ, depth u ≤ 2^246)
    (facts : ∀ u ∈ Ξ, Pf (common ++ raised Ω) (tr progressSite 0 progressSlots u) (2^253)) :
    Pf Γ progressF (2^253 + 20 * 2^247) := by
  obtain ⟨_,v,names⟩ := progressData Ω
  rw [progressEq]
  exact force logic a le_rfl hyps laws (v.weaken inc) (fun i => (names i).weaken inc)
    (fun u hu => (facts u hu).weaken inc) le_rfl

/-- This is the exact progress obligation of `SetProof.Three`. -/
theorem progress (logic : Logic) (laws : Laws (common ++ raised Ω) progressSite)
    (a : Deriv Ξ (progressiveF (invariantF Line.acceptable)) (4*2^246) (2^247))
    (hyps : ∀ u ∈ Ξ, depth u ≤ 2^246)
    (facts : ∀ u ∈ Ξ, Pf (common ++ raised Ω) (tr progressSite 0 progressSlots u) (2^253)) :
    Deriv (common ++ raised Ω) progressF (2^256) (2^254) :=
  pad (derive logic laws (fun _ i => i) a hyps facts) (by decide)

/-- Order laws can instead be supplied using only the order field
and the lifted background. The projected site fills the additional hypothesis in the open proof. -/
theorem progressOfOrder (logic : Logic) (laws : Laws (Prepare.site :: raised Ω) progressSite)
    (a : Deriv Ξ (progressiveF (invariantF Line.acceptable)) (4*2^246) (2^247))
    (hyps : ∀ u ∈ Ξ, depth u ≤ 2^246)
    (facts : ∀ u ∈ Ξ, Pf (common ++ raised Ω) (tr progressSite 0 progressSlots u) (2^253)) :
    Deriv (common ++ raised Ω) progressF (2^256) (2^254) := by
  have inc : extend id (Prepare.site :: raised Ω) (Prepare.site :: (common ++ raised Ω)) := by
    intro u hu
    rw [renameId]
    rcases List.mem_cons.mp hu with rfl | h
    · exact List.mem_cons_self
    · exact .tail _ (List.mem_append.mpr (.inr h))
  have l : Laws (Prepare.site :: (common ++ raised Ω)) progressSite := laws.map inc
  have h := derive logic l (fun _ i => .tail _ i) a hyps facts
  exact pad (h.inlineProof (progressData Ω).1) (by decide)

end Q5Bounds.Frontend.SetProof.Force
end
