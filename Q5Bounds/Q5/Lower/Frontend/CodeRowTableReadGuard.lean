import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutputMul
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutputLow
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableLiteral
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableTree

/-! # Recovering a strict inequality from a checked pair of arithmetic trees -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf pad get extra carry fit ap)
open SetArithmetic (Slots rename three)
open GraphKit (depth depth_ex depth_rename depth_and)
open MatrixEval (Arg E P)
open MatrixEval.Limited (wks top graph)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Calc (test openRegister openLiteral)
open Flag.Read (Reg)
open Unread (Output)
open private Line.rename_plus Line.rename_prod Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m d e j k : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a r i h w v U T D M q l L c b u t : Fin n} {p : HF.Formula n}
  {α β γ : E} {insert form : Bool}

open private Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

private theorem shiftSum (A : Base Γ) (p : Pf Γ (plus x y z) 0)
    (l : Pf Γ (.eq x u) d) (r : Pf Γ (.eq y v) e)
    (t : Pf Γ (.eq z w) j) :
    Pf Γ (plus u v w) (max (max d e) j + 2^220) := by
  have a : Order.AtRank.Agree Strong.K Γ (three x y z) (three u v w) (max (max d e) j+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad l (by omega),pad (Order.AtRank.symm (by decide) A.eq l) (by omega)⟩
    · exact ⟨pad r (by omega),pad (Order.AtRank.symm (by decide) A.eq r) (by omega)⟩
    exact ⟨pad t (by omega),pad (Order.AtRank.symm (by decide) A.eq t) (by omega)⟩
  have h := Order.AtRank.congr A.eq (plus 0 1 2)
    (by rw [Unpair.plusDepth]; decide) _ _ a (by omega)
  rw [Line.rename_plus,Line.rename_plus,Unpair.plusDepth] at h
  exact pad (ap h p) (by omega)

private theorem identify (A : Base Γ) (u : Pf Γ (plus x y z) d)
    (v : Pf Γ (plus x y w) 24) : Pf Γ (.eq z w) (d+300024) := by
  let P := plus x y z
  let Q := plus x y w
  let a := Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q)
  have k := Unpair.LeftProof.sameAdd (x:=x) (y:=y) (u:=z) (v:=w)
    (A.map a).facts.data (A.map a).facts.compare (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have t := k.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad ((t.inlineProof (extra P v)).inlineProof u) (by omega)

private def fresh {m n} (x : Fin n) (f : Fin m → Fin n) : Fin (m+1) → Fin n := Fin.cases x f

private theorem knownAdd (a : Known Γ s f ρ α x d) (b : Known Γ s f ρ β y e)
    (p : Pf Γ (plus x y z) 24) :
    Known Γ s f ρ (.bin .add α β) z (max d e + 2^228) := by
  intro n' Δ g j A C m' u v τ w keep H sz
  let N := (HF.Formula.eq w (g z)).imp .bot
  have bad : Pf (N :: Δ) .bot (max d e+2^220+300027+2^226) := by
    refine Calc.openAdd (s:=u) (f:=v) (ρ:=τ) (a:=α) (b:=β) (z:=w) (A.map (Force.addContext Δ N)) (extra N H) sz ?_
    intro k Θ l t x' y' pair L R sl sr
    let ext := Force.comp (Force.addContext Δ N) t
    let i := Force.comp j ext
    have X := a i (A.map ext) u.bind (fresh (l w) (l ∘ v)) (wks τ) x'
      (fun r => (keep r).push l (l w)) L sl
    have Y := b i (A.map ext) u.bind.bind (fresh x' (fresh (l w) (l ∘ v)))
      (wks (wks τ)) y' (fun r => ((keep r).push l (l w)).push id x') R sr
    have t' := carry i p
    rw [Line.rename_plus] at t'
    have E := identify (A.map ext) (shiftSum (A.map ext) pair X Y (Order.AtRank.refl (by decide) (A.map ext).eq _)) t'
    have no := carry t (get (Γ:=N::Δ) (p:=N) (d:=0) List.mem_cons_self)
    exact Strong.pad (ap no E) (by omega)
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by omega)

private theorem knownNumeral (r : AddSeed.Pf Γ (numeralF x j) 24) (small : j ≤ 31) :
    Known Γ s f ρ (.lit j) x (2^226) := by
  intro n' Δ g e A C m' u v τ z _ H _
  let T := numeralF z j
  let a := Force.addContext Δ T
  have lhs := openLiteral (s:=u) (f:=v) (ρ:=τ) (x:=z) A j small H
  have rhs := Values.carry e r
  rw [Line.rename_num] at rhs
  have b := literalIdentity (x:=z) (A.map a) small (AddSeed.get List.mem_cons_self)
    (AddSeed.extra T rhs)
  exact pad ((b.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof lhs) (by omega)

private theorem liftKnown (p : HF.Formula n) (h : Known Γ s f ρ α x d) :
    Known (p::Γ) s f ρ α x d := by
  intro m' Δ g a
  exact h (Force.comp (Force.addContext Γ p) a)

private theorem cutKnown (q : AddSeed.Pf Γ p 48) (h : Known (p::Γ) s f ρ α x d) :
    Known Γ s f ρ α x (48+d) := by
  intro m' Δ g e A C n' u v τ z keep H sm
  let T := rename g p
  have k : Force.extend g (p::Γ) (T::Δ) := by
    intro a r
    rcases List.mem_cons.mp r with rfl|w
    · exact List.mem_cons_self
    exact .tail _ (e _ w)
  have w := h k (A.map (Force.addContext Δ T)) u v τ z keep (extra T H) sm
  exact w.inlineProof ((Values.carry e q).enlarge (by decide) le_rfl)

private def amount (k : Nat) := 2^226 + (2^228+48) * k

private theorem knownTree (h : Calc.Tree Γ s f ρ α x k) :
    Known Γ s f ρ α x (amount k) := by
  induction h with
  | @reg x j k r _ =>
    intro _ _ _ ext
    exact Known.pad (e:=amount k) (Known.reg r) (by unfold amount;omega) ext
  | @lit x j k nx hj r =>
    intro _ _ _ ext
    exact Known.pad (e:=amount k) (knownNumeral r hj) (by unfold amount;omega) ext
  | @binary x y z a b k o nz eq l r il ir =>
    let t := Calc.equation o x y z
    have h : Pf (t::Γ) t 24 := get List.mem_cons_self
    have left : Known (t::Γ) s f ρ a x (amount k) := liftKnown t il
    have right : Known (t::Γ) s f ρ b y (amount k) := liftKnown t ir
    have next : Known (t::Γ) s f ρ (.bin o a b) z (amount k+2^228) := by
      have h₁ : max (amount k) (amount k) + 2^228 ≤ amount k + 2^228 := by omega
      have h₂ : max (amount k) (amount k) + 2^227 ≤ amount k + 2^228 := by omega
      cases o
      · intro _ _ _ ext
        exact Known.pad (knownAdd left right h) h₁ ext
      · intro _ _ _ ext
        exact Known.pad (Known.mul left right h) h₁ ext
      · intro _ _ _ ext
        exact Known.pad (Known.pair left right h) h₂ ext
    intro _ _ _ ext
    exact Known.pad (e:=amount (k+1)) (cutKnown eq next)
      (by unfold amount; rw [Nat.mul_succ];omega) ext

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter

namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Strong (Pf get pad ap carry extra)
open MatrixEval (E)
open MatrixEval.Limited (wks)
open GraphKit (depth)
open MP.Witness.Reach (Base)
open Item1SchemaChallenge (sig)
open Logic.Special.Counter (knownTree amount)
variable {B : SortContext sig} {n m : Nat} {Γ : List (HF.Formula n)}
  {t : Trail.Stage B m} {f : Fin m → Fin n} {a b : E} {x y : Fin n}

/-- Each operand may be a five-level tree. Specialising the proof of the
right operand uses the extra slot introduced by the left operand. -/
theorem Tree.readLessLong (A : Base Γ) (l : Tree Γ t.slots f t.reg a x 5)
    (r : Tree Γ t.slots f t.reg b y 5)
    (u : Pf Γ (t.view f (.lt a b)) 0) (sm : depth (t.view f (.lt a b)) ≤ 2^245) :
    Pf Γ (.mem x y) (2^231) := by
  let N := (HF.Formula.mem x y).imp .bot
  let e := Force.addContext Γ N
  have bad : Pf (N::Γ) .bot (6*2^228+500) := by
    have v := extra N u
    change Pf _ (test t.slots f (MatrixEval.Limited.compareAt t.reg a b true)) 0 at v
    change depth (test t.slots f (MatrixEval.Limited.compareAt t.reg a b true)) ≤ _ at sm
    rw [MatrixEval.Limited.compareAt] at v sm
    refine openBound (d:=6*2^228+260) v sm le_rfl ?_
    intro m₁ Δ g j₁ x' _ left tail size small
    refine openBound (d:=6*2^228+20) tail small le_rfl ?_
    intro m₂ Θ k j₂ y' _ right cmp size' _
    let j := Force.comp j₁ j₂
    let w := Force.comp e j
    have A' := A.map w
    rw [test,if_pos rfl,MatrixEval.Limited.prev,MatrixEval.Limited.top,Probe.less,Probe.ltAtMap] at cmp
    have raw := Probe.ltTo (x:=k x') (y:=y') A'.facts cmp.arithmetic
    have bound : Pf Θ (.mem (k x') y') (2^220) := raw.enlarge (by decide) le_rfl
    have lx := knownTree l (Force.comp e j₁) (A.map (Force.comp e j₁)) t.slots
      (g ∘ f) t.reg x' (fun p => Unread.Reg.map p g) left size
    have hx : Pf Θ (.eq (k x') (k (g x))) (amount 5) := carry j₂ lx
    let F : Fin (m+1) → Fin m₂ := k ∘ Fin.cases x' (g ∘ f)
    have hy := knownTree r w A' t.slots.bind F (wks t.reg) y'
      (fun p => Unread.Reg.map (Unread.Reg.push (Unread.Reg.map p g) x') k) right size'
    have direct := ap (Order.AtRank.mem (by decide) A'.eq hx hy) bound
    have no : Pf Θ ((HF.Formula.mem (k (g x)) (k (g y))).imp .bot) 0 :=
      carry j (get List.mem_cons_self)
    exact pad (ap no direct) (by unfold amount;decide)
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

theorem Tree.readLess (A : Base Γ) (l : Tree Γ t.slots f t.reg a x 3)
    (r : Tree Γ t.slots f t.reg b y 3)
    (u : Pf Γ (t.view f (.lt a b)) 0) (sm : depth (t.view f (.lt a b)) ≤ 2^245) :
    Pf Γ (.mem x y) (2^231) :=
  Tree.readLessLong A (l.raise (by decide)) (r.raise (by decide)) u sm

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
