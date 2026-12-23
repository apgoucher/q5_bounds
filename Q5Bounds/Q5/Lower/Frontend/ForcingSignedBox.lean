import Q5Bounds.Q5.Lower.Frontend.ForcingSignedReading
import Q5Bounds.Q5.Lower.GraphEnclosure

/-! # Room closure and absoluteness for doubletons -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed.Absolute
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {u v a b : HF.Formula n} {E : Site n} {U p X Y : Fin n}

open GraphKit (closedF)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
variable {x y z w : Fin n}

structure Box (Γ : List (HF.Formula n)) (U : Fin n) (h : Nat) : Prop where
  eqs : EqEnv Γ
  ok : Pf Γ (closedF U) h
  paid : 100 ≤ h

theorem Box.map {f : Fin n → Fin m} (b : Box Γ U h) (i : Force.extend f Γ Δ) :
    Box Δ (f U) h := ⟨b.eqs.map i,carry i b.ok,b.paid⟩

theorem Box.push (b : Box Γ U h) (u : HF.Formula n) :
    Box (u :: Γ) U h := ⟨b.eqs.push u,extra u b.ok,b.paid⟩

theorem Box.below (b : Box Γ U h) (l : Pf Γ (.mem x U) h)
    (k : Pf Γ (.mem y x) h) : Pf Γ (.mem y U) (h+30) := by
  have g := (show Pf Γ (andF _ _) h from b.ok).left (of_decide_eq_true rfl)
  have z : Pf Γ ((HF.Formula.mem x U).imp
      (.all (.imp (.mem 0 x.succ) (.mem 0 U.succ)))) (h+26) :=
    (g.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  have t : Pf Γ ((HF.Formula.mem y x).imp (.mem y U)) (h+29) :=
    ((Force.ap z l).allE y).enlarge (of_decide_eq_true rfl) (by omega)
  exact Force.pad (Force.ap t k) (by omega)

private theorem threeAt {u : HF.Formula (n+3)}
    (g : Pf Γ (.all (.all (.all u))) h) (x y z : Fin n) (s : depth u ≤ 64) :
    Pf Γ (rename (Fin.cases z (Fin.cases y (atSlot x))) u) (h+6) := by
  have t := (g.allE x).enlarge (r:=K) (by simp only [price,K,depth]; omega) le_rfl
  have v := t.specialise y (by simp only [price,K,depth]; omega)
  exact v.specialise z (by simp only [price,K,depth]; omega)

theorem Box.pair (b : Box Γ U h) (l : Pf Γ (.mem x U) h)
    (k : Pf Γ (.mem y U) h) (o : Pf Γ (ordered x y z) 24) :
    Pf Γ (.mem z U) (h+33) := by
  have g := (show Pf Γ (andF _ _) h from b.ok).right (of_decide_eq_true rfl)
  have t : Pf Γ ((HF.Formula.mem x U).imp ((HF.Formula.mem y U).imp
      ((ordered x y z).imp (.mem z U)))) (h+30) :=
    threeAt g x y z (of_decide_eq_true rfl)
  exact Force.pad (Force.ap (Force.ap (Force.ap t l) k) o) (by omega)

theorem Box.grow (b : Box Γ U h) (r : h ≤ d) : Box Γ U d :=
  ⟨b.eqs,Force.pad b.ok r,b.paid.trans r⟩

private theorem orMember (b : Box Γ U h) (l : Pf Γ (.mem x U) h)
    (k : Pf Γ (.mem y U) h) (a : Pf Γ (orF (.eq w x) (.eq w y)) 0) :
    Pf Γ (.mem w U) (h+25) := by
  have pay := b.paid
  have move {v : Fin n} (t : Pf Γ (.mem v U) h) :
      Pf (.eq w v :: Γ) (.mem w U) (h+1) := by
    have E := b.eqs.push (.eq w v)
    exact Force.pad (Force.ap (E.mem (E.symm (get (d:=0) List.mem_cons_self)) (E.refl U))
      (extra _ t)) (by omega)
  exact Force.pad (Order.orCases a (move l) (move k) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

def smallPair (U x y z : Fin n) := rel (doubleton x y z) U id

theorem doubleRead (b : Box Γ U h) (l : Pf Γ (.mem x U) h)
    (k : Pf Γ (.mem y U) h) (m : Pf Γ (.mem z U) h) :
    Reading Γ (doubleton x y z) (smallPair U x y z) 32 (h+96) := by
  let P := HF.Formula.mem 0 z.succ
  let Q := orF (HF.Formula.eq 0 x.succ) (.eq 0 y.succ)
  let G := HF.Formula.mem 0 U.succ
  let W := andF (P.imp Q) (Q.imp P)
  let R := HF.Formula.all (G.imp W)
  let D := HF.Formula.all W
  change Reading Γ D R 32 (h+96)
  refine ⟨of_decide_eq_true rfl,of_decide_eq_true rfl,?_,?_⟩
  · have t : Pf (D :: Γ) D 0 := get List.mem_cons_self
    have u : Pf ((D :: Γ).map (rename Fin.succ)) W 2 :=
      t.fresh.enlarge (of_decide_eq_true rfl) le_rfl
    exact (extra G u).impI.allI.impI.enlarge (of_decide_eq_true rfl) (by omega)
  · let Λ := (R :: Γ).map (rename Fin.succ)
    have t : Pf (R :: Γ) R 0 := get List.mem_cons_self
    have u : Pf Λ (G.imp W) 2 := t.fresh.enlarge (of_decide_eq_true rfl) le_rfl
    have i (A : HF.Formula (n+1)) : Force.extend Fin.succ Γ (A :: Λ) :=
      fun _ hv => .tail _ (.tail _ (List.mem_map_of_mem hv))
    have p : Pf (P :: Λ) G (h+30) :=
      (b.map (i P)).below (carry (i P) m) (get List.mem_cons_self)
    have q : Pf (Q :: Λ) G (h+25) :=
      orMember (x:=x.succ) (y:=y.succ) (w:=0) (b.map (i Q)) (carry (i Q) l)
        (carry (i Q) k) (get List.mem_cons_self)
    have a := Force.ap ((Force.ap (extra P u) p).left (of_decide_eq_true rfl))
      (get (d:=0) List.mem_cons_self)
    have c := Force.ap ((Force.ap (extra Q u) q).right (of_decide_eq_true rfl))
      (get (d:=0) List.mem_cons_self)
    have a' : Pf Λ (P.imp Q) (h+60) := a.impI.enlarge (of_decide_eq_true rfl) (by omega)
    have c' : Pf Λ (Q.imp P) (h+60) := c.impI.enlarge (of_decide_eq_true rfl) (by omega)
    have w := a'.andI c' (of_decide_eq_true rfl)
    exact w.allI.impI.enlarge (of_decide_eq_true rfl) (by omega)

def askAt (U : Fin n) (a : HF.Formula (n+1)) : HF.Formula n :=
  .imp (.all (.imp (.mem 0 U.succ) (.imp a .bot))) .bot

theorem freshAt {A : HF.Formula (n+1)} {Ξ : List (HF.Formula (n+1))}
    (a : Pf Ξ (.mem 0 U.succ) d) (t : Pf Ξ A h) (s : depth A ≤ 96) :
    Pf Ξ (rename Fin.succ (askAt U A)) (max d h+8) := by
  let G := HF.Formula.mem 0 U.succ
  let Z := HF.Formula.all (G.imp (A.imp .bot))
  have o : Pf [Z] Z 0 := get List.mem_cons_self
  have r : Pf (rename Fin.succ Z :: Ξ) (G.imp (A.imp .bot)) 2 := by
    apply (o.fresh.enlarge _ le_rfl).weaken
    · intro p i
      obtain rfl := List.mem_singleton.mp i
      exact List.mem_cons_self
    · simp only [price,K,G,depth]; omega
  have w := Force.ap (Force.ap r (extra _ a)) (extra _ t)
  apply w.impI.enlarge _ (by omega)
  simp only [price,K,depth,depth_rename,Z,G]; omega

theorem openAt {A : HF.Formula (n+1)} (f : Pf Γ (askAt U A) d)
    (b : Pf (A :: .mem 0 U.succ :: Γ.map (rename Fin.succ)) (rename Fin.succ v) h)
    (s : depth A ≤ 96) (r : depth v ≤ 96) : Pf Γ v (max d h+48) := by
  let Ω := v.imp .bot :: Γ
  let Ξ := A :: HF.Formula.mem 0 U.succ :: Ω.map (rename Fin.succ)
  have lifted : Pf Ξ ((rename Fin.succ v).imp .bot) 0 :=
    get (.tail _ (.tail _ List.mem_cons_self))
  have body : Pf Ξ (rename Fin.succ v) h := by
    apply b.weaken
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact List.mem_cons_self
    rcases List.mem_cons.mp ht with rfl | ht
    · exact .tail _ List.mem_cons_self
    exact .tail _ (.tail _ (.tail _ ht))
  have no := (lifted.mp body).impI.impI.allI (Δ := Ω)
  have bad := (extra (v.imp .bot) f).mp no
  apply bad.impI.classical.enlarge _ (by omega)
  simp only [price,K,depth]; omega

theorem combine {P Q A B : HF.Formula n} (d : depth P ≤ 64) (e : depth Q ≤ 64)
    (s : depth A ≤ 64) (r : depth B ≤ 64) (x : Pf Γ (P.imp A) h)
    (y : Pf Γ (Q.imp B) h) : Pf Γ ((andF P Q).imp (andF A B)) (h+52) := by
  let Z := andF P Q
  have t : Pf (Z :: Γ) (andF P Q) 0 := get List.mem_cons_self
  have k : price (andF P Q) ≤ K := by simp only [price,K,depth_and]; omega
  have l := Force.ap (extra Z x) (t.left k)
  have u := Force.ap (extra Z y) (t.right k)
  have a := l.andI u (by simp only [price,K,depth_and]; omega)
  apply a.impI.enlarge _ (by omega)
  simp only [price,K,depth,depth_and,Z]; omega

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed.Absolute
end
