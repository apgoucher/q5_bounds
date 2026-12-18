import Q5Bounds.Q5.Lower.Frontend.CodeLinkLogic
import Q5Bounds.Q5.Lower.Frontend.CodeGroundEquality
import Q5Bounds.Q5.Lower.Frontend.CodeGroundTerms
import Q5Bounds.Q5.Lower.Frontend.CodeRootRead

/-! # Guards for the hidden and explicit numerical witnesses

Weakened terms do not depend on the new slot. Fill the new slot
with zero solely to prove the guard of such a term at the depth
of its actual graph. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Translation
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Root (Num zero succ plus times extendAt val)
open RawEventualStage (numeralLaw)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (Arg shift)
open SetArithmetic (Slots)
open GraphKit (depth depth_ex depth_and)
open VonNeumannArithmetic (ex andF)
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
variable {F : Ctx} {Γ : Assumptions F} {k d n : Nat} {B : SortContext sig}
variable {σ : Sub B F}

abbrev FormB (B : SortContext sig) := MatrixEval.Limited.Form B

def size (s : Slots B [] n) (p : FormB B) : Nat :=
  depth (SetArithmetic.formula S s p)

theorem Guarded.pushZero (h : Guarded Γ σ k d) : Guarded Γ (extendAt σ zero) k d := by
  refine ⟨h.room,h.length,h.law,?_⟩
  intro i
  cases i with
  | here =>
    obtain ⟨a⟩ := h.law
    have r := h.room
    have l := h.length
    exact (zeroGuard a).enlarge (by omega) (by omega)
  | there i => exact h.slots i

theorem Guarded.shifted (h : Guarded Γ σ k d)
    (s : Slots (N::B) [] n) (z : Fin n) (x : Arg B) :
    Deduction Γ (Guards.I (val σ x)) k (d + depth (SetArithmetic.graph S s z (shift x))) := by
  rw [← Root.val_shift σ zero x]
  exact h.pushZero.term s z (shift x)

def Protects (p : FormB (N::B)) : Prop :=
  ∀ {F : Ctx} {Γ : Assumptions F} {k d n : Nat} {σ : Sub B F},
    Guarded Γ σ k d → ∀ (s : Slots (N::B) [] n) (u : Num F),
      formulaRank (Root.plug (extendAt σ u) p) + 16 ≤ k →
      Deduction Γ (Root.plug (extendAt σ u) p) k d →
      Deduction Γ (Guards.I u) k (d + size s p + 16)

def equation (x y : Arg B) : FormB (N::B) :=
  .equal (MatrixEval.Limited.plus (shift x)
    (MatrixEval.Limited.succ MatrixEval.Limited.top)) (shift y)

theorem ltEquation (x y : Arg B) :
    RawEndpoint.lt x y = .existsE N (equation x y) := rfl

theorem equationDepth (s : Slots (N::B) [] n) (x y : Arg B) :
    depth (SetArithmetic.graph S s.up 0 (shift y)) ≤ size s (equation x y) := by
  rw [size,equation,SetArithmetic.formula]
  change _ ≤ depth (ex (andF _ _))
  rw [depth_ex,depth_and]
  omega

theorem ltDepth (s : Slots B [] n) (x y : Arg B) :
    size s.bind (equation x y) ≤ size s (RawEndpoint.lt x y) := by
  rw [ltEquation,size,size,SetArithmetic.formula]
  change _ ≤ depth (ex (andF _ _))
  rw [depth_ex,depth_and]
  omega

theorem guardDifference (x y : Arg B) : Protects (equation x y) := by
  intro F Γ k d n σ h s u _ hyp
  have r := h.room
  have l := h.length
  obtain ⟨law⟩ := h.law
  rw [equation,Root.plug_equal,Root.val_plus,Root.val_shift,Root.val_succ,
    Root.val_top,Root.val_shift] at hyp
  have small := (Guards.difference (val σ x) u (val σ y)).mp hyp
  have upper := h.shifted s.up 0 y
  have bound := equationDepth s x y
  apply (((Guards.down law u (val σ y)).mp upper).mp small).enlarge <;> omega

def testLt (t : Arg B) : FormB (N::B) := RawEndpoint.lt MatrixEval.Limited.top (shift t)

private theorem testAt (h : Guarded Γ σ k d) (s : Slots (N::B) [] n) (u : Num F)
    (t : Arg B) (hyp : Deduction Γ (Root.plug (extendAt σ u) (testLt t)) k (d+1)) :
    Deduction Γ (Guards.I u) k (d + size s (testLt t) + 4) := by
  have r := h.room
  have l := h.length
  obtain ⟨law⟩ := h.law
  rw [testLt,Root.plug_lt,Root.val_top,Root.val_shift] at hyp
  have upper := h.pushZero.shifted s.bind.up 0 (shift t)
  rw [Root.val_shift] at upper
  have bound := (equationDepth s.bind MatrixEval.Limited.top (shift t)).trans
    (ltDepth s MatrixEval.Limited.top (shift t))
  unfold testLt
  apply (((Guards.down law u (val σ t)).mp upper).mp hyp).enlarge <;> omega

theorem guardTest (t : Arg B) : Protects (testLt t) := by
  intro F Γ k d n σ h s u _ hyp
  exact (testAt h s u t (hyp.enlarge le_rfl (by omega))).enlarge le_rfl (by omega)

theorem guardPair (t : Arg B) (q : FormB (N::B)) : Protects ((testLt t).conj q) := by
  intro F Γ k d n σ h s u small hyp
  change formulaRank ((Root.plug (extendAt σ u) (testLt t)).conj (Root.plug (extendAt σ u) q)) + 16 ≤ k at small
  change Deduction Γ ((Root.plug (extendAt σ u) (testLt t)).conj (Root.plug (extendAt σ u) q)) k d at hyp
  have first := testAt h s u t (hyp.left.enlarge (by simp only [formulaRank] at small ⊢; omega) le_rfl)
  have bound : size s (testLt t) ≤ size s ((testLt t).conj q) := by
    rw [size,size,SetArithmetic.formula]
    change _ ≤ depth (andF _ _)
    rw [depth_and]
    omega
  exact first.enlarge le_rfl (by omega)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Translation
end

/-! # Priced Boolean conversion from the implication-only set language -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction.ForcedFinish.Link (both)
open private CodeInduction.ForcedFinish.Link.Convert.get from Q5Bounds.Q5.Lower.Frontend.CodeLinkLogic
open Proof

variable {F : Ctx} {Γ : Assumptions F} {k d e : Nat} {a b p q : Form F}

structure Compare (Γ : Assumptions F) (a p : Form F) (k d : Nat) : Prop where
  left : formulaRank a + 32 ≤ k
  right : formulaRank p + 32 ≤ k
  read : Deduction Γ (a.imp p) k d
  write : Deduction Γ (p.imp a) k d

namespace Compare

theorem raise (u : Compare Γ a p k d) (h : d ≤ e) : Compare Γ a p k e :=
  ⟨u.left,u.right,u.read.enlarge le_rfl h,u.write.enlarge le_rfl h⟩

private theorem pair (f : Deduction Γ a k d) (g : Deduction Γ b k d)
    (r : formulaRank a + 12 ≤ k) (s : formulaRank b + 12 ≤ k) :
    Deduction Γ (both a b) k (d+4) := by
  have t : Deduction ((a.imp (b.imp .falsum)) :: Γ) (a.imp (b.imp .falsum)) 0 0 :=
    .hyp .here
  apply ((t.mp (f.weaken _)).mp (g.weaken _)).intro.enlarge
  · simp only [formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega
  · omega

private theorem arrows (f : Deduction Γ (p.imp a) k d)
    (g : Deduction Γ (b.imp q) k d)
    (ra : formulaRank a + 16 ≤ k) (rb : formulaRank b + 16 ≤ k)
    (rp : formulaRank p + 16 ≤ k) (rq : formulaRank q + 16 ≤ k) :
    Deduction Γ ((a.imp b).imp (p.imp q)) k (d+7) := by
  obtain ⟨x,r,t⟩ := f
  obtain ⟨y,s,u⟩ := g
  refine ⟨.intro (.intro (((y.weaken _).weaken _).mp ((Proof.hyp (.there .here)).mp
    (((x.weaken _).weaken _).mp (.hyp .here))))),?_,?_⟩
  · simp only [rank,formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega
  · simp only [height,← Nat.add_max_add_right,Nat.max_le]; omega

theorem arrow (u : Compare Γ a p k d) (v : Compare Γ b q k d)
    (ha : formulaRank (a.imp b) + 32 ≤ k) (hp : formulaRank (p.imp q) + 32 ≤ k) :
    Compare Γ (a.imp b) (p.imp q) k (d+7) := by
  refine ⟨ha,hp,?_,?_⟩
  simp only [formulaRank,← Nat.add_max_add_right,Nat.max_le] at ha hp
  · exact arrows u.write v.read (by omega) (by omega) (by omega) (by omega)
  · simp only [formulaRank,← Nat.add_max_add_right,Nat.max_le] at ha hp
    exact arrows u.read v.write (by omega) (by omega) (by omega) (by omega)

theorem negated (u : Compare Γ a p k d)
    (ha : formulaRank (a.imp .falsum) + 32 ≤ k) (hp : formulaRank p.neg + 32 ≤ k) :
    Compare Γ (a.imp .falsum) p.neg k (d+12) := by
  obtain ⟨f,r,h⟩ := u.read
  obtain ⟨g,s,t⟩ := u.write
  refine ⟨ha,hp,?_,?_⟩
  · refine ⟨.intro (.notI ((Proof.hyp (.there .here)).mp
      (((g.weaken _).weaken _).mp (.hyp .here)))),?_,?_⟩
    · simp only [formulaRank,← Nat.add_max_add_right,Nat.max_le] at ha hp
      simp only [notI,rank,formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega
    · simp only [notI,height,← Nat.add_max_add_right,Nat.max_le]; omega
  · refine ⟨.intro (.intro (.contradiction
      (((f.weaken _).weaken _).mp (.hyp .here)) (.hyp (.there .here)))),?_,?_⟩
    · simp only [formulaRank,← Nat.add_max_add_right,Nat.max_le] at ha hp
      simp only [rank,rank_contradiction,formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega
    · simp only [height,height_contradiction,← Nat.add_max_add_right,Nat.max_le]; omega

theorem paired (u : Compare Γ a p k d) (v : Compare Γ b q k d)
    (ha : formulaRank (both a b) + 32 ≤ k) (hp : formulaRank (p.conj q) + 32 ≤ k) :
    Compare Γ (both a b) (p.conj q) k (d+16) := by
  have r := u.left
  have s := v.left
  have l := u.right
  have m := v.right
  refine ⟨ha,hp,?_,?_⟩
  · have w : Deduction (both a b :: Γ) (both a b) k 0 :=
      (Deduction.hyp .here).enlarge (Nat.zero_le _) le_rfl
    obtain ⟨x,y⟩ := CodeInduction.ForcedFinish.Link.Convert.get (p:=a) (q:=b) (by omega) w
    apply (((u.read.weaken _).mp x).andI ((v.read.weaken _).mp y)).intro.enlarge
    · simp only [both,formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega
    · omega
  · have w : Deduction (p.conj q :: Γ) (p.conj q) 0 0 := .hyp .here
    have x := ((u.write.weaken _).mp w.left).enlarge
      (show _ ≤ k by simp only [formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega) le_rfl
    have y := ((v.write.weaken _).mp w.right).enlarge
      (show _ ≤ k by simp only [formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega) le_rfl
    apply (pair x y (by omega) (by omega)).intro.enlarge
    · simp only [both,formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega
    · omega

theorem either (u : Compare Γ a p k d) (v : Compare Γ b q k d)
    (ha : formulaRank ((a.imp .falsum).imp b) + 32 ≤ k)
    (hp : formulaRank (p.disj q) + 32 ≤ k) :
    Compare Γ ((a.imp .falsum).imp b) (p.disj q) k (d+16) := by
  have r := u.left
  have s := v.left
  have l := u.right
  have m := v.right
  refine ⟨ha,hp,?_,?_⟩
  · obtain ⟨f,t,h⟩ := u.read
    obtain ⟨g,w,z⟩ := v.read
    refine ⟨.intro (.byCases p (.orL (.hyp .here))
      (.orR (((g.weaken _).weaken _).mp ((Proof.hyp (.there .here)).mp
        (.intro (.contradiction ((((f.weaken _).weaken _).weaken _).mp (.hyp .here))
          (.hyp (.there .here)))))))),?_,?_⟩
    · simp only [byCases,orL,orR,rank,rank_contradiction,formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega
    · simp only [byCases,orL,orR,height,height_contradiction,← Nat.add_max_add_right,Nat.max_le]; omega
  · obtain ⟨f,t,h⟩ := u.write
    obtain ⟨g,w,z⟩ := v.write
    refine ⟨.intro (.intro (.orE (.hyp (.there .here))
      (.falseE ((Proof.hyp (.there .here)).mp
        ((((f.weaken _).weaken _).weaken _).mp (.hyp .here))))
      ((((g.weaken _).weaken _).weaken _).mp (.hyp .here)))),?_,?_⟩
    · simp only [orE,falseE,rank,formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega
    · simp only [orE,falseE,height,← Nat.add_max_add_right,Nat.max_le]; omega

theorem biconditional (u : Compare Γ a p k d) (v : Compare Γ b q k d)
    (ha : formulaRank (both (a.imp b) (b.imp a)) + 32 ≤ k)
    (hp : formulaRank (p.iff q) + 32 ≤ k) :
    Compare Γ (both (a.imp b) (b.imp a)) (p.iff q) k (d+32) := by
  have r := u.left
  have s := v.left
  have l := u.right
  have m := v.right
  have i := u.arrow v (by simp only [both,formulaRank,← Nat.add_max_add_right,Nat.max_le] at ha ⊢; omega)
    (by simp only [formulaRank,← Nat.add_max_add_right,Nat.max_le] at hp ⊢; omega)
  have j := v.arrow u (by simp only [both,formulaRank,← Nat.add_max_add_right,Nat.max_le] at ha ⊢; omega)
    (by simp only [formulaRank,← Nat.add_max_add_right,Nat.max_le] at hp ⊢; omega)
  have e := i.paired j ha (by simp only [formulaRank,← Nat.add_max_add_right,Nat.max_le] at hp ⊢; omega)
  refine ⟨ha,hp,?_,?_⟩
  · obtain ⟨f,t,h⟩ := e.read
    let z := (f.weaken (both (a.imp b) (b.imp a))).mp (Proof.hyp .here)
    refine ⟨.intro (Proof.iffI z.left z.right),?_,?_⟩
    · simp only [z,both,rank,rank_iffI,rank_left,rank_right,formulaRank,← Nat.add_max_add_right,Nat.max_le] at t ⊢; omega
    · simp only [z,height,height_iffI,height_left,height_right,← Nat.add_max_add_right,Nat.max_le]; omega
  · obtain ⟨f,t,h⟩ := e.write
    let z : Proof (p.iff q :: Γ) (p.iff q) := .hyp .here
    refine ⟨.intro ((f.weaken _).mp (Proof.andI z.forward z.backward)),?_,?_⟩
    · simp only [z,both,rank,rank_andI,rank_forward,rank_backward,formulaRank,← Nat.add_max_add_right,Nat.max_le] at t ⊢; omega
    · simp only [z,height,height_andI,height_forward,height_backward,← Nat.add_max_add_right,Nat.max_le]; omega

theorem top (h : 48 ≤ k) :
    Compare Γ (.imp .falsum .falsum) .truth k 3 := by
  refine ⟨by simp only [formulaRank]; omega,by simp only [formulaRank]; omega,?_,?_⟩
  · refine ⟨.intro .trivial,?_,by simp only [Proof.trivial,height]; omega⟩
    simp only [Proof.trivial,rank,formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega
  · refine ⟨.intro (.intro (.hyp .here)),?_,by simp only [height]; omega⟩
    simp only [rank,formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega

theorem bot (h : 48 ≤ k) :
    Compare Γ .falsum .falsum k 1 := by
  have p : Deduction Γ (.imp .falsum .falsum) k 1 := by
    refine ⟨.intro (.hyp .here),?_,le_rfl⟩
    simp only [rank,formulaRank,← Nat.add_max_add_right,Nat.max_le]; omega
  exact ⟨by simp only [formulaRank]; omega,by simp only [formulaRank]; omega,p,p⟩

end Compare
end Q5Bounds.Frontend.SetProof.GroundMatrix
end

/-! # Price for reading bounded arithmetic in any extension of the input

The hypotheses of Core are the common-value equality case and two
domain changes for binders. Both changes have an explicit proof
that the relevant numerical witnesses carry their guards. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Translation
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawEventualStage (numeralLaw)
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MatrixEval (Arg shift)
open SetArithmetic (Slots three)
open GraphKit (depth depth_ex depth_and)
open VonNeumannArithmetic (ex andF)
open private LaverWA0.SetArithmetic.noSlots from Q5Bounds.Theory.Arithmetic
open private Numeric.shift from Q5Bounds.Q5.Lower.Frontend.CodeAll

variable {F : Ctx} {Γ : Assumptions F} {k d n : Nat} {B : SortContext sig}
variable {s : Slots B [] n} {w : Fin n → Raw F} {σ : Sub B F}

abbrev budget : Nat := 2^253

inductive Extension : {F : Ctx} → Assumptions F → Nat → Prop where
  | initial : Extension start budget
  | lift {F : Ctx} {Γ : Assumptions F} {d : Nat} (h : Extension (F:=F) Γ d) (i : Kind) : Extension (liftHyps i Γ) (d+1)
  | weaken {F : Ctx} {Γ : Assumptions F} {d : Nat} (h : Extension (F:=F) Γ d) (p : Form F) : Extension (p :: Γ) (d+1)
  | raise {F : Ctx} {Γ : Assumptions F} {d e : Nat} (h : Extension (F:=F) Γ d) (u : d ≤ e) : Extension Γ e

theorem Extension.length (h : Extension Γ d) : Γ.length + 1024 ≤ d := by
  induction h with
  | initial => decide +kernel
  | lift _ _ ih => simp only [liftHyps,List.length_map]; omega
  | weaken _ _ ih => rw [List.length_cons]; omega
  | raise _ _ ih => omega

theorem Extension.equality (h : Extension Γ d) : Equality.Laws Γ budget d := by
  induction h with
  | initial => exact Equality.startLaws.enlarge (by decide) (by decide)
  | lift _ i ih => exact ih.lift i
  | weaken _ p ih => exact ih.weaken p
  | raise _ u ih => exact ih.enlarge le_rfl u

theorem Extension.law (h : Extension Γ d) : Nonempty (Ref Γ (numeralLaw F)) := by
  induction h with
  | initial => exact ⟨Link.Accept.law⟩
  | lift _ i ih => exact ⟨Numeric.shift i (Classical.choice ih)⟩
  | weaken _ _ ih => exact ⟨.there (Classical.choice ih)⟩
  | raise _ _ ih => exact ih

structure Match (Γ : Assumptions F) (s : Slots B [] n) (w : Fin n → Raw F)
    (σ : Sub B F) (d : Nat) : Prop where
  context : Extension Γ d
  hereditary : ∀ i, Deduction Γ (guard (w (s.bound i))) budget d
  numerical : ∀ i, Deduction Γ (Guards.I (atVar σ i)) budget d
  equal : ∀ i, Deduction Γ (nameEquality (w (s.bound i)) (nu (atVar σ i))) budget d

theorem Match.guards (h : Match Γ s w σ d) : Guarded Γ σ budget d :=
  ⟨by decide,h.context.length,h.context.law,h.numerical⟩

def cost (p : FormB B) : Nat := formulaRank (NumericalEndpoint.translate p)

def charge (s : Slots B [] n) (p : FormB B) : Nat :=
  16 * size s p + 65536 * (1 + cost p)

def Small (s : Slots B [] n) (p : FormB B) : Prop :=
  1024 + 4 * size s p + cost p ≤ budget

def Agreement (p : FormB B) : Prop :=
  ∀ {F : Ctx} {Γ : Assumptions F} {d n : Nat} {s : Slots B [] n}
    {w : Fin n → Raw F} {σ : Sub B F},
    Match Γ s w σ d → Small s p →
    Compare Γ (raw s w p) (numeric σ p) budget (d + charge s p)

variable {p q r : FormB B}

theorem Small.left (h : Small s p) (w : Fin n → Raw F) :
    formulaRank (raw s w p) + 32 ≤ budget := by
  have a : formulaRank (raw s w p) ≤ 18 + 4 * size s p := Line.read_rank _ _
  unfold Small at h
  omega

theorem Small.right (h : Small s p) (σ : Sub B F) :
    formulaRank (numeric σ p) + 32 ≤ budget := by
  have a : formulaRank (numeric σ p) = cost p := CodeReadout.rank_plug _ _
  unfold Small at h
  omega

private theorem descend {j : Nat} (a : Agreement p) (m : Match Γ s w σ d) (h : Small s q)
    (e : size s p + j ≤ size s q) (r : cost p ≤ cost q) :
    Compare Γ (raw s w p) (numeric σ p) budget (d + charge s q - 16*j) := by
  unfold Small at h
  exact (a m (by unfold Small; omega)).raise (by unfold charge; omega)

private theorem reserve (j : Nat) (small : j ≤ 2) (s : Slots B [] n) (q : FormB B) (d : Nat) :
    (d + charge s q - 16*j) + 16*j ≤ d + charge s q := by
  unfold charge
  omega

theorem Agreement.neg (a : Agreement p) : Agreement p.neg := by
  intro F Γ d n s w σ m h
  have u := descend (j:=1) a m h (by simp only [size,SetArithmetic.formula]; change _ ≤ depth (.imp _ .bot); rw [depth]; omega)
    (by simp only [cost,NumericalEndpoint.translate,formulaRank]; omega)
  exact (u.negated (h.left w) (h.right σ)).raise (by have := reserve 1 (by decide) s p.neg d; omega)

theorem Agreement.conj (a : Agreement p) (b : Agreement q) : Agreement (p.conj q) := by
  intro F Γ d n s w σ m h
  have step : size s p + 1 ≤ size s (p.conj q) ∧ size s q + 1 ≤ size s (p.conj q) := by
    unfold size
    rw [SetArithmetic.formula]
    constructor <;> (change _ ≤ depth (andF _ _); rw [depth_and]; omega)
  have rank : cost p ≤ cost (p.conj q) ∧ cost q ≤ cost (p.conj q) := by
    simp only [cost,NumericalEndpoint.translate,formulaRank]; omega
  have u := descend a m h step.1 rank.1
  have v := descend b m h step.2 rank.2
  exact (u.paired v (h.left w) (h.right σ)).raise (by have := reserve 1 (by decide) s (p.conj q) d; omega)

theorem Agreement.disj (a : Agreement p) (b : Agreement q) : Agreement (p.disj q) := by
  intro F Γ d n s w σ m h
  have step : size s p + 1 ≤ size s (p.disj q) ∧ size s q + 1 ≤ size s (p.disj q) := by
    unfold size
    rw [SetArithmetic.formula]
    constructor <;> (change _ ≤ depth (.imp (.imp _ .bot) _); rw [depth,depth]; omega)
  have rank : cost p ≤ cost (p.disj q) ∧ cost q ≤ cost (p.disj q) := by
    simp only [cost,NumericalEndpoint.translate,formulaRank]; omega
  have u := descend a m h step.1 rank.1
  have v := descend b m h step.2 rank.2
  exact (u.either v (h.left w) (h.right σ)).raise (by have := reserve 1 (by decide) s (p.disj q) d; omega)

theorem Agreement.imp (a : Agreement p) (b : Agreement q) : Agreement (p.imp q) := by
  intro F Γ d n s w σ m h
  have step : size s p + 1 ≤ size s (p.imp q) ∧ size s q + 1 ≤ size s (p.imp q) := by
    unfold size
    rw [SetArithmetic.formula]
    constructor <;> (rw [depth]; omega)
  have rank : cost p ≤ cost (p.imp q) ∧ cost q ≤ cost (p.imp q) := by
    simp only [cost,NumericalEndpoint.translate,formulaRank]; omega
  have u := descend a m h step.1 rank.1
  have v := descend b m h step.2 rank.2
  exact (u.arrow v (h.left w) (h.right σ)).raise (by have := reserve 1 (by decide) s (p.imp q) d; omega)

theorem Agreement.iff (a : Agreement p) (b : Agreement q) : Agreement (p.iff q) := by
  intro F Γ d n s w σ m h
  have step : size s p + 2 ≤ size s (p.iff q) ∧ size s q + 2 ≤ size s (p.iff q) := by
    unfold size
    rw [SetArithmetic.formula]
    constructor <;> (change _ ≤ depth (andF (.imp _ _) (.imp _ _)); rw [depth_and,depth,depth]; omega)
  have rank : cost p ≤ cost (p.iff q) ∧ cost q ≤ cost (p.iff q) := by
    simp only [cost,NumericalEndpoint.translate,formulaRank]; omega
  have u := descend a m h step.1 rank.1
  have v := descend b m h step.2 rank.2
  exact (u.biconditional v (h.left w) (h.right σ)).raise (by have := reserve 2 (by decide) s (p.iff q) d; omega)

structure Core : Prop where
  equality : ∀ {B : SortContext sig} (x y : Arg B), Agreement (.equal x y)
  someNumber : ∀ {B : SortContext sig} {p : FormB (N::B)},
    Protects p → Agreement p → Agreement (.existsE N p)
  everyNumber : ∀ {B : SortContext sig} {p q : FormB (N::B)},
    Protects p → Agreement p → Agreement q → Agreement (.forallE N (p.imp q))

theorem Core.less (h : Core) (x y : Arg B) : Agreement (RawEndpoint.lt x y) :=
  h.someNumber (guardDifference x y) (h.equality _ _)

theorem Core.bounded (h : Core) (b : RawEndpoint.Bounded p) : Agreement p := by
  induction b with
  | top =>
    intro F Γ d n s w σ m h
    exact (Compare.top (k:=budget) (by decide)).raise (by unfold charge; omega)
  | bot =>
    intro F Γ d n s w σ m h
    exact (Compare.bot (k:=budget) (by decide)).raise (by unfold charge; omega)
  | eq x y => exact h.equality x y
  | less x y => exact h.less x y
  | neg _ a => exact a.neg
  | and _ _ a b => exact a.conj b
  | or _ _ a b => exact a.disj b
  | imp _ _ a b => exact a.imp b
  | iff _ _ a b => exact a.iff b
  | exLt t _ a =>
    exact h.someNumber (guardPair t _) (Agreement.conj (h.less MatrixEval.Limited.top (shift t)) a)
  | allLt t _ a =>
    exact h.everyNumber (guardTest t) (h.less MatrixEval.Limited.top (shift t)) a

private theorem extensionAt (B : Ctx) :
    Extension (Telescope.extend start B) (budget + B.length) := by
  induction B with
  | nil => exact .initial
  | cons i _ h => exact h.lift i

private theorem withPrefix (h : Extension Γ d) (extra : Assumptions F) :
    Extension (extra ++ Γ) (d + extra.length) := by
  induction extra with
  | nil => exact h
  | cons a _ ih => exact ih.weaken a

private abbrev slots := LaverWA0.SetArithmetic.noSlots.bind.bind.bind

private def env (l n z : Variable F Kind.num) :
    Sub [N,N,N] F := CodeReadout.args (number l) (number n) (number z)

private theorem init {x y : Raw F} {l n z : Variable F Kind.num}
    (h : Extension Γ (budget+32)) (a : Slot Γ x l) (b : Slot Γ y n)
    (c : Deduction Γ (guard (name z)) 0 0) :
    Match Γ slots (three x y (name z)) (env l n z) (budget+64) := by
  have r : 32 ≤ budget := by decide
  have d : 3 ≤ budget + 32 := by decide
  have e : 3 ≤ budget + 64 := by decide
  have lo : budget + 32 + 2 ≤ budget + 64 := by decide
  refine ⟨h.raise (by decide),?_,?_,?_⟩
  · intro i
    cases i with
    | here => exact a.raw.enlarge r e
    | there i =>
      cases i with
      | here => exact b.raw.enlarge r e
      | there i =>
        cases i with
        | here => exact c.enlarge (Nat.zero_le _) (Nat.zero_le _)
        | there i => cases i
  · intro i
    cases i with
    | here => exact a.numeric.enlarge r e
    | there i =>
      cases i with
      | here => exact b.numeric.enlarge r e
      | there i =>
        cases i with
        | here => exact c.enlarge (Nat.zero_le _) (Nat.zero_le _)
        | there i => cases i
  · intro i
    cases i with
    | here => exact (h.equality.matched d a).enlarge le_rfl lo
    | there i =>
      cases i with
      | here => exact (h.equality.matched d b).enlarge le_rfl lo
      | there i =>
        cases i with
        | here => exact (h.equality.matched d (.direct c)).enlarge le_rfl lo
        | there i => cases i

private abbrev compiled (p : MatrixEval.P) : FormB [N,N,N] :=
  MatrixEval.Limited.compile MatrixEval.Limited.top MatrixEval.registers p

private theorem valid (p : MatrixEval.P) (a : Line.ScreenDepth.cost p ≤ 2^240)
    (b : Uniform.testDepth p ≤ 42) :
    Small slots (compiled p) ∧
    budget + 64 + charge slots (compiled p) + 1 ≤ 2^254-10 := by
  have t := Line.ScreenDepth.search_depth p
  rw [Line.searchF,depth_ex,depth_and,depth_ex,depth_and] at t
  have m : size slots (compiled p) ≤ 1020 + 400 * Line.ScreenDepth.cost p := by
    unfold size compiled slots S
    omega
  have r : cost (compiled p) ≤ 42 := (Uniform.table_rank p).trans b
  unfold Small charge budget
  omega

theorem Core.rule (h : Core) : Rule := by
  intro B extra small short p a b x y l n z Δ rawL rawN input matrix
  have t : Extension Δ (budget + 32) :=
    (withPrefix (extensionAt B) extra).raise (by omega)
  have m := init t rawL rawN input
  obtain ⟨j,w⟩ := valid p a b
  have u := h.bounded (MatrixEval.Limited.bounded p MatrixEval.Limited.top MatrixEval.registers) m j
  exact (u.read.mp matrix).enlarge (show max 0 budget ≤ 2^254 by decide) (by rw [Nat.zero_max]; exact w)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Translation
end
