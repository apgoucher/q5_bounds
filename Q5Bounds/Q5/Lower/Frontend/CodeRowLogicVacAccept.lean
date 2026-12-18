import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacTest
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflMember

/-! # Reading the deletion test at the very address used by the ordinary table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Special.Alignment (row rowMap rowSize changeRow)
open MP.Tag (cancel mapPair mapLit conflict)
open MP.Tag.Shell (injective)
open Strong (ap)
variable {T e p i j l r a' b' i' j' t' r' w h v : Fin n}

open Special.Alignment (index indexMap indexSize Address withAddress)
open SetArithmetic (three)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {z' h' : Fin n}

theorem toDeleted (q : Address Γ 1 i z a b t r w)
    (src : Pf Γ (accept i e p c) d) :
    Pf Γ (deleted z a b e p c) (d+200) := by
  have sz := acceptSize i e p c
  have u := (src.allE z).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at u
  simp only [accept,depth] at sz
  have v' := (u.allE a).enlarge (max_le le_rfl (fit (by
    simp only [depth,GraphKit.depth_rename]
    omega))) le_rfl
  rw [Line.rename_comp,rename] at v'
  have o := (v'.allE b).enlarge (max_le le_rfl (fit (by
    simp only [depth,GraphKit.depth_rename]
    omega))) le_rfl
  rw [Line.rename_comp,rename,indexMap,deletedMap] at o
  exact pad (ap o (q.read (by decide))) (by omega)

private theorem acceptIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ z a b, Pf Δ (index 1 (g i) z a b) 0 →
    Pf Δ (deleted z a b (g e) (g p) (g c)) d) :
    Pf Γ (accept i e p c) (d+14) := by
  let P := index 1 i.succ.succ.succ 2 1 0
  let H := Γ.map (rename Fin.succ)
  let Θ := H.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have k : Force.extend Fin.succ H Θ := fun _ h => List.mem_map_of_mem h
  have q := Force.comp j (Force.comp k (Strong.bind Θ P))
  have u := body q 2 1 0 (get List.mem_cons_self)
  have sz := acceptSize i e p c
  apply u.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,max_le_iff]
  simp only [accept,depth] at sz
  simp only [depth,P,Function.comp_apply] at sz ⊢
  unfold Strong.K
  omega

private def six (z a b e p c : Fin n) : Fin 6 → Fin n :=
  Fin.cases z (Fin.cases a (Fin.cases b (three e p c)))

theorem changeDeleted (E : Order.EqEnv Γ) (ok : Pf Γ (deleted z a b e p c) d)
    (ez : Pf Γ (.eq z z') (2^225)) (ea : Pf Γ (.eq a a') (2^225))
    (eb : Pf Γ (.eq b b') (2^225)) :
    Pf Γ (deleted z' a' b' e p c) (max d (2^225)+3000) := by
  have r (z : Fin n) : Pf Γ (.eq z z) (2^225+5) :=
    pad (Order.AtRank.refl (by decide) E z) (by decide)
  have w : Order.AtRank.Agree Strong.K Γ (six z a b e p c) (six z' a' b' e p c) (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))))
    · exact ⟨pad ez (by decide),Order.AtRank.symm (by decide) E ez⟩
    · exact ⟨pad ea (by decide),Order.AtRank.symm (by decide) E ea⟩
    · exact ⟨pad eb (by decide),Order.AtRank.symm (by decide) E eb⟩
    · exact ⟨r _,r _⟩
    · exact ⟨r _,r _⟩
    · exact ⟨r _,r _⟩
  have sz := deletedSize (0 : Fin 6) 1 2 3 4 5
  have l := Order.AtRank.congr E (deleted 0 1 2 3 4 5)
    (by unfold Strong.K;omega) _ _ w (by decide)
  rw [deletedMap,deletedMap] at l
  exact pad (ap l ok) (by omega)

theorem acceptForm (q : Address Γ 1 i z a b t r w)
    (C : MP.Context Γ U) (src : Pf Γ (deleted z a b e p c) d) :
    Pf Γ (accept i e p c) (max d (2^225)+3214) := by
  refine acceptIntro (d:=max d (2^225)+3200) ?_
  intro m Δ g j z' a' b' t
  apply withAddress t (by decide) ((deletedSize ..).trans (by decide))
  intro l Θ f j' h' r' w' t'
  rw [deletedMap]
  have E := Force.comp j j'
  have Q := q.map E
  have C' := C.map E
  have o := carry E src
  rw [deletedMap] at o
  obtain ⟨ez,ea,eb⟩ := Q.equal t' C'
  exact changeDeleted C'.env o ez ea eb

theorem acceptTerm (q : Address Γ 0 i z a b t r w)
    (C : MP.Context Γ U) (e p c : Fin n) :
    Pf Γ (accept i e p c) (2^225) := by
  refine pad (acceptIntro (d:=2^224+130300) ?_) (by decide)
  intro m Δ g j z' a' b' t
  apply withAddress t (by decide) ((deletedSize ..).trans (by decide))
  intro l Θ f j' h' r' w' t'
  rw [deletedMap]
  have E := Force.comp j j'
  have Q := q.map E
  have L := Gate.Label.ofPair (C.map E) (pad Q.label (by decide))
    (pad Q.outer (by decide)) (by decide)
  have o := L.deny (Force.sameContext Θ) (show 1 ≠ 0 by decide) (by decide) t'.label t'.outer
  let R := deleted (f z') (f a') (f b') (f (g e)) (f (g p)) (f (g c))
  apply (extra (R.imp .bot) o).impI.classical.enlarge _ (by decide)
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
