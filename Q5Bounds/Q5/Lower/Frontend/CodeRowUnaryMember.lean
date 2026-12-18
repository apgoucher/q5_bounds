import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCode
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflMember

/-! # Reading and writing semantic unary comparison rows

The tag and three nested pairs use the same address as the logical
substitution test. Equality of addresses identifies the numerical
fields and forces the tag. A tag outside 0 and 1 therefore satisfies
both clauses of the test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open Source.Forcing
open CodeInduction
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Rejection.Probe.Logic.Special.Alignment (index indexMap Address withAddress)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d j : Nat} {Γ : List (HF.Formula n)}
    {a b i U T D x z h r w z' a' b' : Fin n} {head form : Bool}

theorem toRow (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (src : Pf Γ (member head i U T D x) d) :
    Pf Γ (scannedRow head form U T D x z a b) (d+200) := by
  have v : Pf Γ (atIndex head form i U T D x) (d+24) := by
    have s := fit ((memberSize head i U T D x).trans (by decide))
    cases form
    · exact src.left s
    · exact src.right s
  have sz := atIndexSize head form i U T D x
  have u := (v.allE z).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at u
  simp only [atIndex,depth] at sz
  have v' := (u.allE a).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    omega))) le_rfl
  rw [Line.rename_comp,rename] at v'
  have e := (v'.allE b).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename]
    omega))) le_rfl
  rw [Line.rename_comp,rename,indexMap,scannedRowMap] at e
  exact pad (ap e (q.read (by split <;> decide))) (by omega)

private def seven (U T D x z a b : Fin n) : Fin 7 → Fin n :=
  Fin.cases U (Fin.cases T (Fin.cases D (Decoder.four x z a b)))

theorem changeRow (C : MP.Context Γ U) (p : Pf Γ (scannedRow head form U T D x z a b) d)
    (ez : Pf Γ (.eq z z') (2^225)) (ea : Pf Γ (.eq a a') (2^225))
    (eb : Pf Γ (.eq b b') (2^225)) :
    Pf Γ (scannedRow head form U T D x z' a' b') (max d (2^225)+3000) := by
  have e (z : Fin n) : Pf Γ (.eq z z) (2^225+5) :=
    pad (Order.AtRank.refl (by decide) C.env z) (by decide)
  have w : Order.AtRank.Agree Strong.K Γ (seven U T D x z a b) (seven U T D x z' a' b') (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))))))
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨e _,e _⟩
    · exact ⟨pad ez (by decide),Order.AtRank.symm (by decide) C.env ez⟩
    · exact ⟨pad ea (by decide),Order.AtRank.symm (by decide) C.env ea⟩
    · exact ⟨pad eb (by decide),Order.AtRank.symm (by decide) C.env eb⟩
  have sz := scannedRowSize head form (0 : Fin 7) 1 2 3 4 5 6
  have l := Order.AtRank.congr C.env (scannedRow head form 0 1 2 3 4 5 6)
    (by unfold Strong.K;omega) _ _ w (by decide)
  rw [scannedRowMap,scannedRowMap] at l
  exact pad (ap l p) (by omega)

private theorem atIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ z a b, Pf Δ (index (if form then 1 else 0) (g i) z a b) 0 →
    Pf Δ (scannedRow head form (g U) (g T) (g D) (g x) z a b) d) :
    Pf Γ (atIndex head form i U T D x) (d+14) := by
  let P := index (if form then 1 else 0) i.succ.succ.succ 2 1 0
  let H := Γ.map (rename Fin.succ)
  let Θ := H.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ H Θ := fun _ h => List.mem_map_of_mem h
  have e := Force.comp j (Force.comp k (Strong.bind Θ P))
  have u := body e 2 1 0 (get List.mem_cons_self)
  have sz := atIndexSize head form i U T D x
  apply u.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,max_le_iff]
  simp only [atIndex,depth] at sz
  simp only [depth,P,Function.comp_apply] at sz ⊢
  unfold Strong.K
  omega

private theorem atCase (q : Address Γ j i z a b h r w) (C : MP.Context Γ U)
    (hj : j ≤ 4) (k : Bool)
    (src : (if k then 1 else 0) = j → Pf Γ (scannedRow head k U T D x z a b) d) :
    Pf Γ (atIndex head k i U T D x) (max d (2^225)+3214) := by
  refine atIntro (d:=max d (2^225)+3200) ?_
  intro m Δ g e z' a' b' t
  apply withAddress t (by split <;> decide) ((scannedRowSize ..).trans (by decide))
  intro l Θ f j' h' r' w' t'
  rw [scannedRowMap]
  have E := Force.comp e j'
  have Q := q.map E
  have C' := C.map E
  by_cases same : (if k then 1 else 0) = j
  · have w := carry E (src same)
    rw [scannedRowMap] at w
    obtain ⟨ez,ea,eb⟩ := Q.equal t' C'
    exact changeRow C' w ez ea eb
  · have L := Rejection.Gate.Label.ofPair C' (pad Q.label (by decide))
      (pad Q.outer (by decide)) (by omega)
    have o := L.deny (Force.sameContext Θ) same (by split <;> decide) t'.label t'.outer
    let R := scannedRow head k (f (g U)) (f (g T)) (f (g D)) (f (g x)) (f z') (f a') (f b')
    have sz : depth R ≤ 201 := scannedRowSize ..
    apply (extra (R.imp .bot) o).impI.classical.enlarge _ (by omega)
    simp only [Strong.K,price,depth]
    omega

theorem memberOf (q : Address Γ (if form then 1 else 0) i z a b h r w)
    (C : MP.Context Γ U) (src : Pf Γ (scannedRow head form U T D x z a b) d) :
    Pf Γ (member head i U T D x) (max d (2^225)+3300) := by
  have each (k : Bool) : Pf Γ (atIndex head k i U T D x) (max d (2^225)+3214) := by
    refine atCase q C (by split <;> decide) k ?_
    intro e
    have eq : k = form := by cases k <;> cases form <;> first | rfl | contradiction
    exact eq.symm ▸ src
  have sm := fit ((memberSize head i U T D x).trans (by decide))
  exact pad ((each false).andI (each true) sm) (by omega)

theorem ofExtra (q : Address Γ j i z a b h r w) (C : MP.Context Γ U)
    (lo : 2 ≤ j) (hi : j ≤ 4) :
    Pf Γ (member head i U T D x) (2^226) := by
  have each (k : Bool) : Pf Γ (atIndex head k i U T D x) (max 0 (2^225)+3214) := by
    refine atCase q C hi k ?_
    intro h
    split at h <;> omega
  have sm := fit ((memberSize head i U T D x).trans (by decide))
  exact pad ((each false).andI (each true) sm) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment.Finite
end
