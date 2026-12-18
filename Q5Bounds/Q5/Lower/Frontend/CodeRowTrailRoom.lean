import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailMax

/-! # A common strict bound for all the registers used by the report -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Strong (Pf K get pad ap extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {B : SortContext sig} {f : Fin m → Fin n}

open SetArithmetic (three)

open MP.Witness.Reach (Base)
open DecoderArithmetic.Unpair (before)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {x y L : Fin n} {Q : HF.Formula n}

/-- Produce a fresh number slot and retain its successor equation,
both usable as height-zero hypotheses at the cheaper arithmetic rank. -/
theorem nextNumber (A : Base Γ) (nx : AddSeed.Pf Γ (number x) 0)
    (size : depth Q ≤ 2^245)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ z, AddSeed.Pf Δ (number z) 0 →
      AddSeed.Pf Δ (successor (g x) z) 0 → Pf Δ (rename g Q) d) :
    Pf Γ Q (d+1000) := by
  let N := number (0 : Fin (n+1))
  let S := successor x.succ 0
  let R := andF N S
  let Θ := R :: Γ.map (rename Fin.succ)
  have j := Force.comp (Strong.bind Γ R) (Force.comp (Force.addContext Θ N)
    (Force.addContext (N :: Θ) S))
  have h : Pf Θ R 0 := get List.mem_cons_self
  have u := use j 0 (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have c : price R ≤ Strong.K := of_decide_eq_true rfl
  have z := (u.inlineProof (extra N (h.right c))).inlineProof (h.left c)
  have i := DecoderArithmetic.Values.successorAt A.facts.data (AddSeed.pad nx (by decide))
  have t : Pf Γ (ex R) 732 := i.enlarge (by decide) le_rfl
  have k : price Q + 64 ≤ Strong.K := by unfold price Strong.K; omega
  exact pad (t.exE (q:=Q) (p:=R) z (of_decide_eq_true rfl) k) (by omega)

/-- Cut in the finitely many strict inequalities before the caller
requests them. A repeated slot needs no distinctness hypothesis. -/
private theorem install (xs : List (Fin n))
    (a : ∀ x ∈ xs, AddSeed.Pf Γ (.mem x L) e)
    (use : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
       (∀ x ∈ xs, AddSeed.Pf Δ (.mem x L) 0) → Pf Δ Q d) :
    Pf Γ Q (d+e*xs.length) := by
  induction xs generalizing Γ with
  | nil =>
    have i : Force.extend id Γ Γ := by
      intro p k
      rw [renameId]
      exact k
    exact use i (by simp)
  | cons x xs ih =>
    let H := HF.Formula.mem x L
    have k := Force.addContext Γ H
    have b := ih (Γ:=H :: Γ) (fun r i => AddSeed.extra H (a r (.tail _ i))) (by
      intro Δ g h
      refine use (Force.comp k g) ?_
      intro t i
      rcases List.mem_cons.mp i with rfl | i
      · exact AddSeed.get (g _ List.mem_cons_self)
      exact h t i)
    have v := (a x List.mem_cons_self).enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
    exact pad (b.inlineProof v) (by rw [List.length_cons,Nat.mul_succ]; omega)

theorem above (A : Base Γ) (xs : List (Fin n)) (ny : AddSeed.Pf Γ (number y) 0)
    (nums : ∀ x ∈ xs, AddSeed.Pf Γ (number x) 0)
    (len : xs.length ≤ 16) (size : depth Q ≤ 2^245)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ L, AddSeed.Pf Δ (number L) 0 →
      (∀ x ∈ xs, AddSeed.Pf Δ (.mem (g x) L) 0) → Pf Δ (rename g Q) d) :
    Pf Γ Q (d+2^234) := by
  refine pad (maximum (d:=d+2^232+1000) A xs ny nums size ?_) (by omega)
  intro Δ j z nz b
  refine nextNumber (A.map j) nz size ?_
  intro m Θ g k L nL s
  have h : ∀ t ∈ xs.map g, AddSeed.Pf Θ (.mem t L) (2^228) := by
    intro t i
    obtain ⟨x,v,rfl⟩ := List.mem_map.mp i
    have a := DecoderArithmetic.Values.carry k (b x v)
    have q : AddSeed.Pf Θ (before (g x) (g z)) (2^223*xs.length+4) := a
    exact AddSeed.pad (AddSeed.ap (AddAdvance.successorTest (AddSeed.pad s (by decide)) (g x)).2 q)
      (by omega)
  refine pad (install (d:=d) _ h ?_) (by rw [List.length_map]; omega)
  intro Ξ o w
  have i := Force.comp (Force.comp j k) o
  have t := use i L (DecoderArithmetic.Values.num o nL)
    (fun x a => w (g x) (List.mem_map_of_mem a))
  exact t

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
