import Q5Bounds.Q5.Lower.Frontend.CodeEquationMap

/-! # The five hypotheses of a side of a graph certificate -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force (Pf Site valid edge tr N K get pad ap carry)
open EqLogic (active included bothSides eqAt memAt)
open Certificate (tripleF belowF)
open private Prepare.MapProof Prepare.closeOne from Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareBlock

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z g : Fin n} {f : Fin n → Fin m}

open private Q5Bounds.Choice.SetForcing.Certificate.goodF
  from Q5Bounds.Choice.AtomicConstruction

def good (w : Site n) (g : Fin n) :=
  Q5Bounds.Choice.SetForcing.Certificate.goodF g w.carrier w.order
def cert (w : Site n) (g p x y : Fin n) := andF (good w g) (tripleF g p x y)

theorem goodDepth (w : Site n) (g : Fin n) : depth (good w g) ≤ 67 := by
  have r := depth_rename (SetArithmetic.three g w.carrier w.order) (good ⟨1,2,2⟩ 0)
  exact r.le.trans (by decide +kernel)

theorem certDepth (w : Site n) (g p x y : Fin n) : depth (cert w g p x y) ≤ 69 := by
  have h := goodDepth w g
  have k : depth (tripleF g p x y) = 30 := rfl
  rw [cert,depth_and,k]
  omega

theorem renGood (f : Fin n → Fin m) : rename f (good w g) = good (w.map f) (f g) := rfl
theorem renCert (f : Fin n → Fin m) : rename f (cert w g p x y) =
    cert (w.map f) (f g) (f p) (f x) (f y) := rfl

theorem carryGood (i : Force.extend f Γ Δ) (h : Pf Γ (good w g) d) :
    Pf Δ (good (w.map f) (f g)) d := carry i h

theorem eqShape (w : Site n) (p x y : Fin n) : eqAt w p x y =
    ex (cert (w.map Fin.succ) 0 p.succ x.succ y.succ) := rfl

theorem certify (hg : Pf Γ (good w g) d) (t : Pf Γ (tripleF g p x y) e) :
    Pf Γ (eqAt w p x y) (max d e+36) := by
  have h := hg.andI t (Mem.cap (certDepth w g p x y) (by decide))
  have r := Mem.cap (EqLogic.eqDepth w p x y) (by decide)
  rw [eqShape] at r ⊢
  exact Deriv.exI g h r

def first (w : Site n) (p : Fin n) :=
  belowF 0 p.succ w.carrier.succ w.order.succ
def leftChild (w : Site n) (x : Fin n) :=
  Certificate.activeF 1 0 x.succ.succ w.carrier.succ.succ w.order.succ.succ
def second (w : Site n) :=
  belowF (0 : Fin (n+3)) 2 w.carrier.succ.succ.succ w.order.succ.succ.succ
def third (w : Site n) :=
  belowF (0 : Fin (n+4)) 1 w.carrier.succ.succ.succ.succ w.order.succ.succ.succ.succ
def rightChild (w : Site n) (y : Fin n) :=
  Certificate.activeF 1 0 y.succ.succ.succ.succ.succ
    w.carrier.succ.succ.succ.succ.succ w.order.succ.succ.succ.succ.succ

/-- Slots v,s,r,u,q followed by the original environment. -/
def line (w : Site n) (p x y : Fin n) (j : HF.Formula (n+5)) :=
  HF.Formula.all ((first w p).imp (.all ((leftChild w x).imp (.all ((second w).imp
    (ex (andF (third w) (ex (andF (rightChild w y) j)))))))))

def inner (Γ : List (HF.Formula n)) (w : Site n) (p x y : Fin n) :=
  bind (bind (bind (bind (bind Γ (first w p)) (leftChild w x)) (second w))
    (third w)) (rightChild w y)

theorem mapLine {u v : HF.Formula (n+5)}
    (h : Step (inner Γ w p x y) u v d) :
    Step Γ (line w p x y u) (line w p x y v) (d+264) :=
  keepAll (keepAll (keepAll (keepEx (keepEx h))))

abbrev shift (i : Fin n) : Fin (n+5) := i.succ.succ.succ.succ.succ
def side (w : Site n) (g p x y : Fin n) := line w p x y (tripleF (shift g) 1 3 0)
def direct (w : Site n) (p x y : Fin n) := line w p x y (eqAt (w.map shift) 1 3 0)

theorem sideDepth (w : Site n) (g p x y : Fin n) : depth (side w g p x y) ≤ 60 := by
  have r := depth_rename (Fin.cases g (Atomic.five p x y w.carrier w.order)) (side ⟨4,5,5⟩ 0 1 2 3)
  exact r.le.trans (by decide +kernel)

theorem directDepth (w : Site n) (p x y : Fin n) : depth (direct w p x y) ≤ 90 := by
  have h := EqLogic.childDepth (w.map Fin.succ) 0 x.succ y.succ
  have e : depth (first w p) ≤ 88 := by
    change depth (Mem.link (w.map Fin.succ) 0 p.succ) ≤ 88
    rw [Mem.link,depth_and,EqLogic.edgeDepth]
    exact Nat.add_le_add_right (max_le (by decide : 0 ≤ 86) (by decide)) 2
  exact Nat.succ_le_succ (Nat.succ_le_succ (max_le e h))

theorem intoInner (Γ : List (HF.Formula n)) (w : Site n) (p x y : Fin n) :
    Force.extend shift Γ (inner Γ w p x y) := by
  let t := bind Γ (first w p)
  let u := bind t (leftChild w x)
  let r := bind u (second w)
  let s := bind r (third w)
  exact Force.comp (liftBind (Γ:=Γ) (a:=first w p))
    (Force.comp (liftBind (Γ:=t) (a:=leftChild w x))
      (Force.comp (liftBind (Γ:=u) (a:=second w))
        (Force.comp (liftBind (Γ:=r) (a:=third w)) (liftBind (Γ:=s) (a:=rightChild w y)))))

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end

/-! # A graph certifying equality proves both forced inclusions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms.Equation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open Force (Pf Site valid edge tr N K get pad ap carry)
open EqLogic (active included bothSides eqAt memAt)
open Certificate (tripleF belowF)
open private Prepare.MapProof Prepare.closeOne from Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareBlock

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z g : Fin n} {f : Fin n → Fin m}

open private Q5Bounds.Choice.SetForcing.Certificate.goodF from Q5Bounds.Choice.AtomicConstruction
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
def sides (w : Site n) (g p x y : Fin n) :=
  andF (side w g p x y) (side w g p y x)

theorem applyGood (hg : Pf Γ (good w g) d) (t : Pf Γ (tripleF g p x y) d) :
    Pf Γ (sides w g p x y) (d+7) := by
  have rank := Mem.cap (goodDepth w g) (by decide)
  have u : Pf Γ ((tripleF g p x y).imp (sides w g p x y)) (d+6) :=
    (((hg.allE p).allE x).allE y).enlarge (by
      unfold good Q5Bounds.Choice.SetForcing.Certificate.goodF at rank
      simp only [price,depth,depth_rename,rename] at rank ⊢
      omega) le_rfl
  exact pad (ap u t) (by omega)

theorem sidesDepth (w : Site n) (g p x y : Fin n) : depth (sides w g p x y) ≤ 63 := by
  have a := sideDepth w g p x y
  have b := sideDepth w g p y x
  rw [sides,depth_and]; omega

theorem bothDepth (w : Site n) (p x y : Fin n) : depth (bothSides w p x y) ≤ 94 := by
  have a := EqLogic.inclDepth w p x y
  have b := EqLogic.inclDepth w p y x
  rw [bothSides,depth_and]; omega

theorem directShape (w : Site n) (p x y : Fin n) :
    direct w p x y = .all ((first w p).imp (EqLogic.children (w.map Fin.succ) 0 x.succ y.succ)) :=
  rfl

theorem curry (h : Pf Γ (direct w p x y) d) : Pf Γ (included w p x y) (max d 24+12) := by
  let Λ := EqLogic.lower Γ w p
  have a : Pf Λ (first w p) 24 :=
    (get (.tail _ List.mem_cons_self) : Pf Λ (valid (w.map Fin.succ) 0) 0).andI
      (get List.mem_cons_self : Pf Λ (edge (w.map Fin.succ) 0 p.succ) 0)
      (of_decide_eq_true rfl)
  have k := Mem.cap (directDepth w p x y) (by decide)
  rw [directShape] at h k
  have u := h.fresh.enlarge (max_le le_rfl k) le_rfl
  have f := u.weaken (Θ:=Λ) fun _ i => .tail _ (.tail _ i)
  exact pad (EqLogic.introLower (ap f a)) (by omega)

theorem useStep {a b : HF.Formula n} (h : Step Γ a b d) (t : Pf Γ a e)
    (ha : depth a ≤ 1024) (hb : depth b ≤ 1024) : Pf Γ b (max d e+3) := by
  apply (t.cut (h (Mem.cheap ha le_rfl) (Mem.cheap hb le_rfl))).enlarge
  · simp only [price,K,depth]; omega
  · omega

theorem liftSide (hg : Pf Γ (good w g) 24) (t : Pf Γ (side w g p x y) 55) :
    Pf Γ (included w p x y) 340 := by
  have j := carryGood (intoInner Γ w p x y) hg
  have m : Step Γ (side w g p x y) (direct w p x y) (60+264) := by
    apply mapLine
    intro _ _
    exact certify (j.weaken fun _ i => .tail _ i)
      (get List.mem_cons_self : Pf _ (tripleF (shift g) 1 3 0) 0)
  have h := useStep m t ((sideDepth ..).trans (by decide)) ((directDepth ..).trans (by decide))
  exact pad (curry h) (by decide)

theorem unpack (h : Pf Γ (cert w g p x y) 0) :
    Pf Γ (bothSides w p x y) 364 := by
  have room := Mem.cap (certDepth w g p x y) (by decide)
  have good := h.left room
  have both := applyGood good (h.right room)
  have cap := Mem.cap (sidesDepth w g p x y) (by decide)
  exact (liftSide good (both.left cap)).andI (liftSide good (both.right cap))
    (Mem.cap (bothDepth ..) (by decide))

theorem forward (Γ : List (HF.Formula n)) (w : Site n) (p x y : Fin n) :
    Pf Γ ((eqAt w p x y).imp (bothSides w p x y)) 512 := by
  let Ξ := eqAt w p x y :: Γ
  have h : Pf Ξ (eqAt w p x y) 0 := get List.mem_cons_self
  have a := EqLogic.eqDepth w p x y
  have b := bothDepth w p x y
  have k := Mem.cheap a (by decide)
  rw [eqShape] at h k
  have body : Pf (cert (w.map Fin.succ) 0 p.succ x.succ y.succ :: Ξ.map (rename Fin.succ))
      (rename Fin.succ (bothSides w p x y)) 364 := by
    rw [bothSides,Line.rename_and,EqLogic.renIncl,EqLogic.renIncl]
    exact unpack (g:=0) (get List.mem_cons_self)
  apply (h.exE (q:=bothSides w p x y) body k (Mem.cheap b (by decide))).impI.enlarge _ (by decide)
  simp only [price,depth,K]; omega

end Q5Bounds.Frontend.SetProof.Atoms.Equation
end
