import Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceNumbers

/-! # Which entries survive an update at the new endpoint

The law excluding membership cycles of length two suffices. Given y ∈ v,
an empty key and the old key y both differ from v. For i ∈ y, neither i
nor a successor j of i can equal v. Otherwise y ∈ i or y = i, both
impossible. This argument needs no induction on the number predicate.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

abbrev neg (p : HF.Formula n) := p.imp .bot

def noCycle : HF.Formula 0 := .all (.all (.imp (.mem 1 0) (neg (.mem 0 1))))

def retain (g h v : Fin n) : HF.Formula n :=
  .all (.all (.imp (neg (.eq 1 v.succ.succ))
    (.imp (entry g.succ.succ 1 0) (entry h.succ.succ 1 0))))

theorem retainDepth (g h v : Fin n) : depth (retain g h v) = 28 := by
  simp only [retain, neg, depth, entryDepth]
  rfl

structure Keep (Γ : List (HF.Formula n)) (g h y v : Fin n) : Prop where
  env : Env Γ
  reg : Order.closed n noCycle ∈ Γ
  hit : Pf Γ (.mem y v) 512
  stay : Pf Γ (retain g h v) 96

theorem Keep.push (k : Keep Γ g h y v) (p : HF.Formula n) :
    Keep (p :: Γ) g h y v :=
  ⟨k.env.push p, .tail _ k.reg, extra p k.hit, extra p k.stay⟩

theorem Keep.next (k : Keep Γ g h y v) (p : HF.Formula (n+1)) :
    Keep (p :: Γ.map (rename Fin.succ)) g.succ h.succ y.succ v.succ :=
  ⟨k.env.next p, .tail _ (List.mem_map_of_mem (f:=rename Fin.succ) k.reg), AddSeed.raise p k.hit, AddSeed.raise p k.stay⟩

theorem Keep.asymm (k : Keep Γ g h y v) (t : Pf Γ (.mem i y) 0) :
    Pf Γ (neg (.mem y i)) 5 := by
  have a : Deriv Γ (.all (.all (.imp (.mem 1 0) (neg (.mem 0 1))))) 0 0 := .hyp k.reg
  exact (((a.allE i).allE y).mp t).enlarge (of_decide_eq_true rfl) le_rfl

theorem Keep.notSelf (k : Keep Γ g h y v) : Pf Γ (neg (.mem y y)) 8 := by
  have t : Pf (.mem y y :: Γ) (.mem y y) 0 := get List.mem_cons_self
  exact (ap ((k.push _).asymm t) t).impI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem Keep.notEqual (k : Keep Γ g h y v) (t : Pf Γ (.mem i y) 0) :
    Pf Γ (neg (.eq y i)) 24 := by
  let Δ := HF.Formula.eq y i :: Γ
  have e := k.env.push (.eq y i)
  have d : Pf Δ (.eq y i) 0 := get List.mem_cons_self
  have m := ap (e.mem (e.symm d) (e.refl y)) (extra _ t)
  exact (ap (extra _ k.notSelf) m).impI.enlarge (of_decide_eq_true rfl) (by decide)

theorem Keep.before (k : Keep Γ g h y v) (t : Pf Γ (.mem i y) 0)
    (s : Pf Γ (successor i j) 256) : Pf Γ (neg (.mem y j)) 320 := by
  let Δ := HF.Formula.mem y j :: Γ
  have u : Pf Δ (.mem y j) 0 := get List.mem_cons_self
  have f := ap (extra _ (successorTest s y).1) u
  have bad := ap (extra _ (k.notEqual t)) (ap f (extra _ (k.asymm t)))
  exact bad.impI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem Keep.separate (k : Keep Γ g h y v) (s : Pf Γ (neg (.mem y i)) 320) :
    Pf Γ (neg (.eq i v)) 520 := by
  let Δ := HF.Formula.eq i v :: Γ
  have e := k.env.push (.eq i v)
  have d : Pf Δ (.eq i v) 0 := get List.mem_cons_self
  have m := ap (e.mem (e.refl y) (e.symm d)) (extra _ k.hit)
  exact (ap (extra _ s) m).impI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem applyRetain (r : Pf Γ (retain g h v) 96) (i a : Fin n) :
    Pf Γ (.imp (neg (.eq i v)) (.imp (entry g i a) (entry h i a))) 100 := by
  apply ((r.allE i).allE a).enlarge _ le_rfl
  simp only [price,depth_rename,depth,entryDepth,neg,K,cap]
  decide

theorem Keep.copy (k : Keep Γ g h y v) (s : Pf Γ (neg (.mem y i)) 320)
    (m : Pf Γ (entry g i a) 128) : Pf Γ (entry h i a) 522 :=
  ap (ap (applyRetain k.stay i a) (k.separate s)) m

theorem Keep.initial (k : Keep Γ g h y v) (s : Pf Γ (empty i) 24)
    (m : Pf Γ (entry g i a) 128) : Pf Γ (entry h i a) 522 := by
  have e : Pf Γ (neg (.mem y i)) 320 := (s.allE y).enlarge (of_decide_eq_true rfl) (by decide)
  exact k.copy e m

end Q5Bounds.Frontend.SetProof.AddAdvance
end
