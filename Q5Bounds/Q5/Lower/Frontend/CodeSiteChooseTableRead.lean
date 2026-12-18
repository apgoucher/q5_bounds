import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTable

/-! # The separated table records only true stage comparisons -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.HistoryTable
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
variable {k t s g h l r q u v : Fin n}

private theorem inject (E : EqEnv Γ)
    (a : Pf Γ (ordered τ k w) 24) (b : Pf Γ (ordered s l w) 24) :
    Pf Γ (.eq τ s) 544 ∧ Pf Γ (.eq k l) 544 := by
  let P := ordered τ k w
  let Q := ordered s l w
  have u := ((E.push P).push Q).injective (x:=τ) (y:=k) (u:=s) (v:=l) (w:=w)
    (.tail _ List.mem_cons_self) List.mem_cons_self
  exact ⟨(u.1.inlineProof (Order.extra _ b)).inlineProof a,
    (u.2.inlineProof (Order.extra _ b)).inlineProof a⟩

private theorem same (E : EqEnv Γ)
    (i : Pf Γ (.eq τ s) 544) (k : Pf Γ (.eq x u) 1600) (l : Pf Γ (.eq y v) 1600)
    (a : Pf Γ (relationF τ x y) 48) : Pf Γ (relationF s u v) 7000 := by
  have h : ∀ j, Pf Γ (.eq (three τ x y j) (three s u v j)) 1600 :=
    Fin.cases (pad i (by decide)) (Fin.cases k (Fin.cases l (fun i => i.elim0)))
  have z := dep_relation (0 : Fin 3) 1 2
  have e := E.substitute (relationF (0 : Fin 3) 1 2) (z.trans (by decide))
    (three τ x y) (three s u v) h
  rw [renameRelation,renameRelation] at e
  exact pad (ap e a) (by omega)

private theorem decode (E : EqEnv Γ) (o : Pf Γ (ordered s l w) 24)
    (i : Pf Γ (ordered u v l) 24) (z : Pf Γ (components w τ k x y) 0) :
    Pf Γ (relationF s u v) 7000 := by
  have j := Hit.mk z (Order.Compose.small (componentsSize ..))
  unfold components at j
  obtain ⟨eq,h⟩ := inject E j.left.pf o
  let R := ordered x y k
  let P := HF.Formula.eq k l
  have t := ((Graph.changePair (x:=x) (y:=y) (p:=l) (t:=k) ((E.push R).push P)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)).inlineProof
      (Order.extra R h)).inlineProof j.right.left.pf
  let Q := ordered x y l
  obtain ⟨a,b⟩ := inject (τ:=x) (k:=y) (E.push Q)
    (get List.mem_cons_self) (Order.extra Q i)
  exact same E eq (pad (a.inlineProof t) (by decide)) (pad (b.inlineProof t) (by decide))
    j.right.right.pf

private theorem readAt (E : EqEnv Γ) (o : Pf Γ (ordered s l w) 24)
    (i : Pf Γ (ordered u v l) 24) (h : Pf Γ (chosen w) 100) :
    Pf Γ (relationF s u v) 7200 := by
  let j := shiftSlots n 4
  let P := components (j w) 3 2 1 0
  have f : Force.extend j Γ (P :: Γ.map (rename j)) :=
    fun _ x => .tail _ (List.mem_map_of_mem x)
  have b := decode (E.map f) (s:=j s) (l:=j l) (w:=j w)
    (u:=j u) (v:=j v) (τ:=3) (k:=2) (x:=1) (y:=0)
    (carry f o) (carry f i) (get List.mem_cons_self)
  have q : Pf (P :: Γ.map (rename j)) (rename j (relationF s u v)) 7000 :=
    by rw [renameRelation]; exact b
  exact pad (openBlock (n:=n) (m:=4) (u:=P) (v:=relationF s u v) h q
    (Order.room (Order.Compose.small (chosenSize w)))
    (Order.room (Order.Compose.small (dep_relation ..)))) (by decide)

theorem read (E : EqEnv Γ) (h : Pf Γ (spec g V) 0)
    (c : Pf Γ (tripleF g s u v) 0) : Pf Γ (relationF s u v) 7300 := by
  let P := andF (ordered u.succ v.succ 0) (entry g.succ s.succ 0)
  let Q := andF (ordered s.succ.succ 1 0) (.mem 0 g.succ.succ)
  let i := added P Γ
  let j := added Q (P :: Γ.map (rename Fin.succ))
  let f := Force.comp i j
  have z := carry f h
  rw [specMap] at z
  have a : Hit Γ (ex P) 0 := ⟨c,Order.Compose.small (dep_triple ..)⟩
  have b : Hit (P :: Γ.map (rename Fin.succ)) (ex Q) 24 := a.opened.right
  have l := (atRow z 0).left.ap b.opened.right.pf
  have t := readAt (E.map f) b.opened.left.pf
    (u:=u.succ.succ) (v:=v.succ.succ) (carry j a.opened.left.pf) (pad l.right.pf (by decide))
  refine pad (a.elim (p:=relationF s u v) (e:=7248) ?_
    (Order.Compose.small (dep_relation ..))) (by decide)
  refine b.elim (p:=rename Fin.succ (relationF s u v)) (e:=7200) ?_
  rw [renameRelation,renameRelation]
  exact done t

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.HistoryTable
end
