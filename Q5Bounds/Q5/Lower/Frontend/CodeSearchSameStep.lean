import Q5Bounds.Q5.Lower.Frontend.CodeNumericCases
import Q5Bounds.Q5.Lower.Frontend.CodeCheckRealise

/-! # Membership induction for reflecting equality of checks

Given a member of one ground set, its check is available in the parent
graph. It is forced to be a member of the other check. At a refinement,
an active child checks an actual member of the other ground set. Apply
the induction hypothesis to these two children. The conclusion is ground
membership, independent of the refinement and both witnesses.

Use the same argument in reverse, with symmetry at the refinement, so
the induction hypothesis always applies at a member of the first set.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Same
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force Decide
open Decide.Numericity (CheckRules)
open Atoms.EqLogic (eqAt memAt carryEq renEq eqDepth)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p a b c x y z : Fin n}

open private Decide.openChild from Q5Bounds.Q5.Lower.Frontend.CodeDecideGround
attribute [local irreducible] checkAt eqAt memAt

def Earlier (Γ : List (HF.Formula n)) (w : Site n) (a : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ c d z u p, Pf Δ (.mem c (f a)) 512 → Pf Δ (checkAt z c) 512 →
      Pf Δ (checkAt u d) 512 → Pf Δ (Force.valid (w.map f) p) 512 →
      Pf Δ (eqAt (w.map f) p z u) T → Pf Δ (.eq c d) J

theorem Earlier.map (h : Earlier Γ w a) (i : Force.extend f Γ Δ) :
    Earlier Δ (w.map f) (f a) := fun j => h (Force.comp i j)

/-- Reflecting equality of checks uses the two extensionality laws and
the ability to activate a checked member of a checked set. It does not
need a set containing the checks of every natural number. -/
structure ChecksOnly (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  eq : Order.EqEnv Γ
  data : Foundation.Data Γ w
  realise : Realise Γ w

theorem ChecksOnly.map (r : ChecksOnly Γ w) (i : Force.extend f Γ Δ) :
    ChecksOnly Δ (w.map f) :=
  ⟨r.eq.map i,r.data.map i,fun j => r.realise (Force.comp i j)⟩

theorem ChecksOnly.ofNumeric (r : CheckRules Γ w) : ChecksOnly Γ w :=
  ⟨r.eq,r.data,r.realise⟩

private def Matches (Γ : List (HF.Formula n)) (w : Site n) (a b : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ c d z u p, Pf Δ (.mem c (f a)) 512 → Pf Δ (.mem d (f b)) 512 →
      Pf Δ (checkAt z c) 512 → Pf Δ (checkAt u d) 512 →
      Pf Δ (Force.valid (w.map f) p) 512 → Pf Δ (eqAt (w.map f) p z u) 512 →
      Pf Δ (.eq c d) (J+5)

private theorem Matches.map (h : Matches Γ w a b) (i : Force.extend f Γ Δ) :
    Matches Δ (w.map f) (f a) (f b) := fun j => h (Force.comp i j)

private theorem deny (r : ChecksOnly Γ w) (h : Matches Γ w a b)
    (v : Pf Γ (Force.valid w p) 512) (u : Pf Γ (checkAt y b) 512)
    (m : Pf Γ (.mem c a) 512) (s : Pf Γ (checkAt z c) 512)
    (g : Pf Γ (memAt w p z y) (J+1000)) (no : Pf Γ (N (.mem c b)) 512) :
    Pf Γ .bot (J+1160) := by
  have h' := Force.self r.data.order (pad v (by decide))
  apply Foundation.witness (q:=p) (e:=T+1) (k:=J+100) g (pad v (by decide)) h'
  intro k Θ f i q t valid _ active same
  have o := Decide.children r.eq w i q (f y) (f b) t valid (carryCheck i u) active
  apply pad (Decide.openChild (P:=.bot) (d:=J+40) o (of_decide_eq_true rfl) ?_) (by decide)
  intro Λ j mem chk
  have l := Force.comp i j
  have valid' := carryValid j valid
  have same' := carryEq j same
  have checked := carryCheck l s
  have eq := h (f:=Fin.succ ∘ f) l (f c).succ 0 (f z).succ t.succ q.succ
    (carry l m) (pad mem (by decide)) checked chk valid' same'
  have E := r.eq.map l
  have z' := ap (E.mem (E.symm eq) (E.refl (f b).succ)) mem
  have bad : Pf Λ (N (.mem (f c).succ (f b).succ)) 512 := carry l no
  exact pad (ap bad z') (by decide)

private theorem withCheck (r : ChecksOnly Γ w) (h : Matches Γ w a b)
    (v : Pf Γ (Force.valid w p) 512) (l : Pf Γ (checkAt x a) 512)
    (u : Pf Γ (checkAt y b) 512) (eq : Pf Γ (eqAt w p x y) T)
    (m : Pf Γ (.mem c a) 512) (s : Pf Γ (checkAt z c) 512) :
    Pf Γ (.mem c b) (J+1170) := by
  have act := r.realise (sameContext Γ) p x a c z v l m s
  have mem := Decide.childMember r.data v act
  have refl := ap (r.data.here.refl p z) v
  have g := Decide.transport r.data v refl eq mem
  have i := addContext Γ (N (.mem c b))
  have bad := deny (r.map i) (Matches.map h i) (carryValid i v) (carryCheck i u)
    (carry i m) (carryCheck i s) (pad (Foundation.carryMem i g) (by decide))
    (get List.mem_cons_self)
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) le_rfl

private theorem includeAt (r : ChecksOnly Γ w) (h : Matches Γ w a b)
    (v : Pf Γ (Force.valid w p) 512) (l : Pf Γ (checkAt x a) 512)
    (u : Pf Γ (checkAt y b) 512) (eq : Pf Γ (eqAt w p x y) T) (m : Pf Γ (.mem c a) 512) :
    Pf Γ (.mem c b) (J+1218) := by
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=checkAt 0 c.succ)
  have t := withCheck (z:=0) (r.map i) (Matches.map h i) (carryValid i v)
    (carryCheck i l) (carryCheck i u) (carryEq i eq) (carry i m) (get List.mem_cons_self)
  have small := checkDepth 0 c.succ
  exact (familyChild l m).exE (q:=.mem c b) t
    (by rw [price,depth_ex]; unfold K; omega) (of_decide_eq_true rfl)

private theorem includeFresh (r : ChecksOnly Γ w) (h : Matches Γ w a b)
    (v : Pf Γ (Force.valid w p) 512) (l : Pf Γ (checkAt x a) 512)
    (u : Pf Γ (checkAt y b) 512) (eq : Pf Γ (eqAt w p x y) T) :
    Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 a.succ) (.mem 0 b.succ)) (J+1220) := by
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=.mem 0 a.succ)
  have t := includeAt (c:=0) (r.map i) (Matches.map h i) (carryValid i v)
    (carryCheck i l) (carryCheck i u) (carryEq i eq) (get List.mem_cons_self)
  exact t.impI.enlarge (of_decide_eq_true rfl) le_rfl

theorem stepOf (r : ChecksOnly Γ w) (e : Order.closed n GroundMatrix.Equality.extF ∈ Γ)
    (h : Earlier Γ w a) (v : Pf Γ (Force.valid w p) 512)
    (l : Pf Γ (checkAt x a) 512) (u : Pf Γ (checkAt y b) 512)
    (eq : Pf Γ (eqAt w p x y) 512) : Pf Γ (.eq a b) (2^246) := by
  have fwd : Matches Γ w a b := by
    intro k Θ f i c d z t q m _ ck read valid same
    exact pad (h i c d z t q m ck read valid (pad same (by decide))) (by decide)
  have rev : Matches Γ w b a := by
    intro k Θ f i c d z t q _ m ck read valid same
    have s := (r.data.map i).symmetry valid same
    exact (r.eq.map i).symm (h i d c t z q m read ck valid s)
  have l' := includeFresh r fwd v l u (pad eq (by decide))
  have r' := includeFresh r rev v u l (r.data.symmetry v eq)
  have both := l'.andI r' (of_decide_eq_true rfl)
  have all := (Deriv.allI (Δ:=Γ) both).enlarge (show _ ≤ K from of_decide_eq_true rfl) le_rfl
  exact pad (ap (CheckUnique.extAt (get (d:=0) e) a b) all) (by decide)

theorem step (r : CheckRules Γ w) (e : Order.closed n GroundMatrix.Equality.extF ∈ Γ)
    (h : Earlier Γ w a) (v : Pf Γ (Force.valid w p) 512)
    (l : Pf Γ (checkAt x a) 512) (u : Pf Γ (checkAt y b) 512)
    (eq : Pf Γ (eqAt w p x y) 512) : Pf Γ (.eq a b) (2^246) :=
  stepOf (ChecksOnly.ofNumeric r) e h v l u eq

end Q5Bounds.Frontend.SetProof.Search.Reflection.Same
end
