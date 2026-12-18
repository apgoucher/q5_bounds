import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoinCore

/-! # One finite accepted table containing two accepted tables

Acceptance is the literal conjunction of the seventeen numerical
row laws. Each old justification remains available at every address.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Strong (Pf K pad get)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {A B C : Fin n} {Q : HF.Formula n}
    {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}

private theorem mergeTrivial : Merge 0 (.imp .bot .bot : HF.Formula 1) := by
  intro m d Γ f g h l r u sm a _
  exact pad a (by omega)

theorem Merge.bundle {L : List (HF.Formula 1)} {q : HF.Formula 1}
    (h : ∀ p ∈ L, Merge 0 p) (last : Merge 0 q) : Merge 0 (Proof.bundle L q) := by
  induction L with
  | nil => exact last
  | cons p ps ih => exact Merge.both (h p List.mem_cons_self) (ih (fun t z => h t (.tail _ z)))

attribute [local irreducible] Merge in
theorem mergeSeventeen : Merge 0 (combined Rest.rest) := by
  have rest : Merge 0 Rest.rest := Merge.bundle mergeRest mergeTrivial
  refine Merge.both mergeBasic (Merge.bundle (L:=rows) ?_ rest)
  intro p h
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact mergeTail
  · exact mergeNext
  · exact mergeNeg
  · exact mergeGate _
  · exact mergeGate _
  · exact mergeGate _
  exact mergeGate _

private theorem size : depth (combined Rest.rest) ≤ 1000 :=
  combinedSize (Rest.small.trans (by decide))

attribute [local irreducible] combined Rest.rest

theorem merge (u : Union Γ A B C)
    (l : Pf Γ (accepts (combined Rest.rest) A) d)
    (r : Pf Γ (accepts (combined Rest.rest) B) d) :
    Pf Γ (accepts (combined Rest.rest) C) (d+400000) := by
  have away (i : Fin 1) (h : i ≠ 0) : False := h (Subsingleton.elim ..)
  have out := mergeSeventeen (fun _ => A) (fun _ => B) (fun _ => C)
    (fun i h => (away i h).elim) (fun i h => (away i h).elim)
    u (size.trans (by decide)) l r
  exact pad out (by have := size; omega)

theorem withMerge (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (fa : Pf Γ (finite A) d) (fb : Pf Γ (finite B) d)
    (l : Pf Γ (accepts (combined Rest.rest) A) d)
    (r : Pf Γ (accepts (combined Rest.rest) B) d) (sz : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ W, Union Δ (f A) (f B) W → Pf Δ (finite W) 0 →
      Pf Δ (accepts (combined Rest.rest) W) 0 → Pf Δ (rename f Q) e) :
    Pf Γ Q (max (d+2^225) e + 1000) := by
  refine pad (withFiniteUnion (e:=max (d+400000) e + 10) h paid fa fb sz ?_) (by omega)
  intro m Δ f j W u ft
  have l' := Strong.carry j l
  have r' := Strong.carry j r
  rw [renameAccepts] at l' r'
  let law := accepts (combined Rest.rest) W
  have a := Force.addContext Δ law
  have out := go (Force.comp j a) W (u.map a) (Strong.extra law ft) (get List.mem_cons_self)
  apply ((merge u l' r').cut out).enlarge
  · have sm : depth law ≤ 1000 := by unfold law accepts; rw [depth_rename]; exact size
    change _ ≤ K
    unfold law at sm
    simp only [Function.comp_def,id_eq,price,depth,depth_rename,K]
    omega
  · omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
