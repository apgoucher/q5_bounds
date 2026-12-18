import Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsGraph

/-! # Read the least witness at the actual pair of arguments -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.CollectBounds
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose Decide
open GraphKit.Orders (regularF inLevelF dep_in)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {θ x i j s V g w u y α β : Fin n} {R : HF.Formula (k+2)}
  {σ : Fin k → Fin n} {f : Fin n → Fin m} {Q : HF.Formula n}
  {count : k ≤ 8} {size : depth R ≤ 300}

private theorem inject (E : EqEnv Γ)
    (a : Pf Γ (ordered x i w) 24) (b : Pf Γ (ordered y j w) 24) :
    Pf Γ (.eq x y) 544 ∧ Pf Γ (.eq i j) 544 := by
  let P := ordered x i w
  let Q := ordered y j w
  have u := ((E.push P).push Q).injective (x:=x) (y:=i) (u:=y) (v:=j) (w:=w)
    (.tail _ List.mem_cons_self) List.mem_cons_self
  exact ⟨(u.1.inlineProof (Order.extra _ b)).inlineProof a,
    (u.2.inlineProof (Order.extra _ b)).inlineProof a⟩

private theorem changeSlots (E : EqEnv Γ) (size : depth R ≤ 300) (p : Pf Γ (.eq x y) 544)
    (q : Pf Γ (.eq i j) 544) (a : Pf Γ (least R σ θ x i) 24) :
    Pf Γ (least R σ θ y j) 6000 := by
  let μ : Fin (k+1) → Fin n := Fin.cases θ σ
  let u : Fin (k+3) → Fin n := Fin.cases x (Fin.cases i μ)
  let v : Fin (k+3) → Fin n := Fin.cases y (Fin.cases j μ)
  let ν : Fin k → Fin (k+3) := fun b => b.succ.succ.succ
  have eq : ∀ b, Pf Γ (.eq (u b) (v b)) 544 :=
    Fin.cases p (Fin.cases q fun b => pad (E.refl (μ b)) (by decide))
  have z := leastSize size ν 2 0 1
  have s := E.substitute _ (z.trans (by decide)) u v eq
  rw [renLeast,renLeast] at s
  exact pad (ap s a) (by omega)

theorem readAt (E : EqEnv Γ) (size : depth R ≤ 300) (o : Pf Γ (ordered x i w) 24)
    (h : Pf Γ (chosen R σ θ w) 100) : Pf Γ (least R σ θ x i) 6400 := by
  let T := andF (ordered 1 0 w.succ.succ)
    (least R (fun a => (σ a).succ.succ) θ.succ.succ 1 0)
  let f := Force.comp (added (ex T) Γ) (added T (ex T :: Γ.map (rename Fin.succ)))
  have a : Hit Γ (ex (ex T)) 100 := ⟨h,Order.Compose.small (chosenSize size ..)⟩
  have b := a.opened.opened
  have w' : Pf _ (ordered x.succ.succ i.succ.succ w.succ.succ) 24 := carry f o
  obtain ⟨p,q⟩ := inject (E.map f) b.left.pf w'
  have r := changeSlots (E.map f) size p q b.right.pf
  refine pad (a.elim (p:=least R σ θ x i) (e:=6048) ?_
    (Order.Compose.small (leastSize size ..))) (by decide)
  refine a.opened.elim (p:=rename Fin.succ (least R σ θ x i)) (e:=6000) ?_
  rw [renLeast,renLeast]
  exact done r

theorem read (E : EqEnv Γ) (size : depth R ≤ 300) (tab : Pf Γ (spec R σ θ g V) 0)
    (h : Pf Γ (entry g x i) 0) : Pf Γ (least R σ θ x i) 16000 := by
  let T := andF (ordered x.succ i.succ 0) (.mem 0 g.succ)
  let f := added T Γ
  have a : Hit Γ (ex T) 0 := ⟨h,of_decide_eq_true rfl⟩
  have t := carry f tab
  rw [renSpec] at t
  have z := (row size t 0).left.ap a.opened.right.pf
  have p := readAt (E.map f) size a.opened.left.pf (pad z.right.pf (by decide))
  refine pad (a.elim (p:=least R σ θ x i) (e:=6400) ?_
    (Order.Compose.small (leastSize size ..))) (by decide)
  rw [renLeast]
  exact done p

end Q5Bounds.Frontend.SetProof.CollectBounds
end
