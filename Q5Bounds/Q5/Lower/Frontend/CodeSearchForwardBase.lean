import Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectBase
import Q5Bounds.Q5.Lower.Frontend.CodeSearchSameInduction
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitTotal

/-! # Forward transfer by induction on the ground second argument

Fix a condition and the first argument with its live check. Quantify over
the second check and over the entire output, so recursive calls can use
any live checks supplied by ground totality.

At zero use the ground seed and uniqueness to identify the output with
the first argument for addition, or with zero for multiplication. At a
successor choose the preceding ground value. The ground advance and
uniqueness identify the claimed output with the next value. To use the
forced advance transfer that last step by the successor comparison for
addition, and by the already established addition comparison for
multiplication. This avoids choosing iteration graphs in the forcing
extension. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force Decide
open DecoderArithmetic.Values (rel renRel)
open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b c x y z : Fin n} {R : HF.Formula 3}
attribute [local irreducible] checkAt Force.tr rel

open Line.Ground (beforeF inductionF progressiveF depth_induction)
open Foundation (close reopenAt)
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

private abbrev up (a : Fin n) := a.succ.succ.succ

def test (R : HF.Formula 3) (w : Site n) (p a x b y c z : Fin n) :=
  (number b).imp ((named w y).imp ((checkAt y b).imp
    ((number c).imp ((named w z).imp ((checkAt z c).imp
      ((rel R a b c).imp (tr w p (three x y z) R)))))))

def claim (R : HF.Formula 3) (w : Site n) (p a x b : Fin n) : HF.Formula n :=
  .all (.all (.all (test R (w.map up) (up p) (up a) (up x) (up b) 2 1 0)))

def earlier (R : HF.Formula 3) (w : Site n) (p a x b : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 b.succ) (claim R (w.map Fin.succ) p.succ a.succ x.succ 0))

def stage (R : HF.Formula 3) (w : Site n) (p a x : Fin n) : HF.Formula n :=
  .all (.imp (earlier R (w.map Fin.succ) p.succ a.succ x.succ 0)
    (claim R (w.map Fin.succ) p.succ a.succ x.succ 0))

def allChecks (R : HF.Formula 3) (w : Site n) (p a x : Fin n) : HF.Formula n :=
  .all (claim R (w.map Fin.succ) p.succ a.succ x.succ 0)

theorem renTest (f : Fin n → Fin m) (w : Site n) (p a x b y c z : Fin n) :
    rename f (test R w p a x b y c z) =
    test R (w.map f) (f p) (f a) (f x) (f b) (f y) (f c) (f z) := by
  simp only [test,rename,Line.rename_number,renCheck,named,renRel,
    tr,Line.Ground.renameTranslate,SetArithmetic.three_map]
  rfl

theorem renClaim (f : Fin n → Fin m) (w : Site n) (p a x b : Fin n) :
    rename f (claim R w p a x b) = claim R (w.map f) (f p) (f a) (f x) (f b) := by
  rw [claim,rename,rename,rename,renTest]
  rfl

theorem renEarlier (f : Fin n → Fin m) (w : Site n) (p a x b : Fin n) :
    rename f (earlier R w p a x b) = earlier R (w.map f) (f p) (f a) (f x) (f b) := by
  rw [earlier,rename,rename,renClaim]
  rfl

theorem trDepth (s : depth R ≤ 200) (w : Site n) (p : Fin n) (τ : Fin 3 → Fin n) :
    depth (tr w p τ R) ≤ 1000 := by
  have h : depth (tr w p τ R) ≤ 86+4*depth R := by unfold tr; exact Line.Ground.depth_bound ..
  omega

theorem testDepth (s : depth R ≤ 200) (w : Site n) (p a x b y c z : Fin n) :
    depth (test R w p a x b y c z) ≤ 1010 := by
  have u := checkDepth y b
  have v := checkDepth z c
  have g := trDepth s w p (three x y z)
  have h : depth (number b) ≤ 1000 := of_decide_eq_true rfl
  have j : depth (number c) ≤ 1000 := of_decide_eq_true rfl
  simp only [test,rel,depth_rename,named,depth]
  omega

theorem claimDepth (s : depth R ≤ 200) (w : Site n) (p a x b : Fin n) :
    depth (claim R w p a x b) ≤ 1013 := by
  have h := testDepth s (w.map up) (up p) (up a) (up x) (up b) 2 1 0
  simp only [claim,depth]
  omega

theorem room {P : HF.Formula n} (h : depth P ≤ 10000) : price P ≤ K := by
  unfold price K
  omega

theorem useClaim (s : depth R ≤ 200) (u : Pf Γ (claim R w p a x b) d)
    (k : Args Γ w (three a b c) (three x y z)) (g : Pf Γ (rel R a b c) T) :
    Pf Γ (tr w p (three x y z) R) (max d T+13) := by
  have h := (((u.allE y).allE c).allE z)
  simp only [rename,renTest] at h
  have q : Pf Γ (test R w p a x b y c z) (d+6) := by
    apply h.enlarge _ le_rfl
    refine max_le (max_le (max_le le_rfl ?_) ?_) ?_
    · exact room ((claimDepth s w p a x b).trans (by decide))
    · exact room ((Nat.add_le_add_right (Nat.add_le_add_right (testDepth s ..) 1) 1).trans (by decide))
    · exact room ((Nat.add_le_add_right (testDepth s ..) 1).trans (by decide))
  have l := pad (e:=max d T+9) (ap (ap (ap q (k.num 1)) (k.live 1)) (k.check 1)) (by omega)
  exact pad (ap (ap (ap (ap l (k.num 2)) (k.live 2)) (k.check 2)) g) (by omega)

theorem useEarlier {i j v u : Fin n} (s : depth R ≤ 200)
    (h : Pf Γ (earlier R w p a x b) 0) (m : Pf Γ (.mem i b) T)
    (k : Args Γ w (three a i v) (three x j u)) (g : Pf Γ (rel R a i v) T) :
    Pf Γ (tr w p (three x j u) R) (T+16) := by
  have t := claimDepth s (w.map Fin.succ) p.succ a.succ x.succ 0
  have q := (h.allE i).enlarge (max_le le_rfl (room (by simp only [depth]; omega))) le_rfl
  rw [rename,renClaim] at q
  have y : Pf Γ (claim R w p a x i) (T+1) := ap q m
  exact pad (useClaim s y k g) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end
