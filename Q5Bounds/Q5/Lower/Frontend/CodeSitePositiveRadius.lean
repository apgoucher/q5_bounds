import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonForced
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingValues
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailRoom
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagUnit

/-! # The pair radius for comparison of emitted witnesses

A pair J(x,y) strictly exceeds x when y is positive. In the lower half
of the square interval x < y ≤ J(x,y). In the upper half we have
x ≤ x²+x < (x²+x)+y. Thus K = J(R,2) gives a strict upper bound both for
R itself and for the pairs with first input below R and second below 2.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open AddSeed
open Row.MP.Witness.Reach (Base)
open private Row.Rejection.Probe.Logic.Special.Counter.binary
  from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingValues
open Row.Rejection.Trail (nextNumber)
open Values (carry num fit room succMap)
open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open private Unpair.twoOpen Unpair.underTwo from Q5Bounds.Q5.Lower.Frontend.CodeDecoderNext
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n d : Nat} {Γ : List (HF.Formula n)} {i x y z R : Fin n}

private theorem aboveUpper (F : Commutative.Facts Γ) (hy : Pf Γ (.mem i y) 512)
    (h : Pf Γ (Unpair.upper x y z) 0) : Pf Γ (.mem x z) (2^222) := by
  let q := andF (plus (1 : Fin (n+2)) x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ)
  let p := andF (prodF x.succ.succ x.succ.succ 1) q
  have r : price (Unpair.upper x y z) ≤ AddSeed.K := by rw [price,Unpair.upperDepth]; decide
  have d : depth p ≤ 200 := by simp only [p,q,depth_and,Unpair.prodDepth,Unpair.plusDepth]; decide
  have a : Pf (Unpair.twoOpen Γ p) p 0 := get List.mem_cons_self
  have rp := fit (d.trans (by decide))
  have rq : price q ≤ AddSeed.K := by simp only [q,price,depth_and,Unpair.plusDepth]; decide
  have k := Unpair.underTwo Γ p
  have B := F.map k
  have s := (a.right rp).left rq
  have t := (a.right rp).right rq
  have left := Commutative.secondSum B.data B.compare B.left B.addInd B.ind B.difference s
  have right := Row.MP.Strict.positive B (i:=i.succ.succ) (carry k hy) t
  have v := Row.MP.Strict.weakStrict B (pad (Unpair.plusNumber s) (by decide))
    (pad (Unpair.plusNumber t) (by decide)) left right
  have b : Pf (ex p :: Γ.map (rename Fin.succ)) (ex p) 0 := get List.mem_cons_self
  have l := b.exE (q:=.mem x.succ z.succ) v
    (room (by rw [depth_ex];omega)) (of_decide_eq_true rfl)
  exact pad ((h.right r).exE (p:=ex p) (q:=.mem x z) l
    (room (by rw [depth_ex,depth_ex];omega)) (of_decide_eq_true rfl)) (by decide)

private theorem aboveLeft (A : Base Γ) (ny : Pf Γ (number y) 0) (nz : Pf Γ (number z) 0)
    (hy : Pf Γ (successor i y) 0) (g : Pf Γ (pairF x y z) 0) :
    Pf Γ (.mem x z) (2^224) := by
  let l := Unpair.lower x y z
  let u := Unpair.upper x y z
  have r : Pf (l :: Γ) l 0 := get List.mem_cons_self
  have h := (Commutative.pair A.facts (pad ny (by decide)) (pad g (by decide))).2
  have lo := Row.MP.Strict.strictWeak (A.map (Force.addContext Γ l)).facts
    (pad (extra l ny) (by decide)) (pad (extra l nz) (by decide))
    (r.left (show price l ≤ AddSeed.K by rw [price,Unpair.lowerDepth];decide)) (extra l h)
  have hi := aboveUpper (x:=x) (z:=z) (A.map (Force.addContext Γ u)).facts
    (pad (extra u (AddAdvance.selfMember A.facts.data.basis.env (pad hy (by decide)))) (by decide))
    (get List.mem_cons_self)
  have w : Pf Γ (orF l u) 0 := g
  exact pad (Unpair.splitAt w lo hi (by rw [Unpair.lowerDepth];decide)
    (by rw [Unpair.upperDepth];decide) (of_decide_eq_true rfl)) (by decide)

private theorem two (y : Fin n) (one : Strong.Pf Γ (numeralF x 1) 60)
    (next : Pf Γ (successor x y) 0) : Strong.Pf Γ (numeralF y 2) 96 := by
  simp only [numeralF] at one ⊢
  have s : Strong.Pf Γ (successor x y) 24 := next.enlarge (by decide) (by decide)
  exact Deriv.exI x (one.andI s (of_decide_eq_true rfl)) (of_decide_eq_true rfl)

theorem withPairRadius (A : Base Γ) (nR : Pf Γ (number R) 0)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ K o, Pf Δ (number K) 0 → Pf Δ (number o) 0 → Pf Δ (numeralF o 2) 0 →
      Pf Δ (pairF (f R) o K) 0 → Pf Δ (.mem (f R) K) 0 → Strong.Pf Δ .bot d) :
    Strong.Pf Γ .bot (d+2^230) := by
  refine Strong.pad (Row.Rejection.Probe.Logic.Special.Counter.binary (d:=d+2^225+5300)
    (pad (Values.zero A.facts.data) (by decide)) (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ j nz zero
  refine nextNumber (Q:=.bot) (d:=d+2^225+4300) (A.map j) nz (of_decide_eq_true rfl) ?_
  intro m Θ g k o no s
  have e : Strong.Pf Θ (numeralF (g 0) 0) 0 := by
    rw [numeralF]
    exact (carry k zero).enlarge (by decide) le_rfl
  have one := Row.Rejection.Flag.unitTest e (s.enlarge (by decide) (by decide))
  have h := Force.comp j k
  refine nextNumber (Q:=.bot) (d:=d+2^225+3300) (A.map h) no (of_decide_eq_true rfl) ?_
  intro l Φ f r v nv t
  have u := Strong.carry r one
  rw [Line.rename_num] at u
  have a := two v u t
  have p := Force.comp h r
  refine Row.Rejection.Probe.Logic.Special.Counter.join (d:=d+2^225) (A.map p)
    (pad (num p nR) (by decide)) (pad nv (by decide)) ?_
  intro Ξ b nk graph
  have c := Force.comp p b
  have lt := aboveLeft (A.map c) (num b nv) nk (succMap b t) graph
  have val := Strong.carry b a
  rw [Line.rename_num] at val
  let P := numeralF v.succ 2
  let Q := HF.Formula.mem ((f (g R.succ)).succ) 0
  have i := Force.comp (Force.addContext Ξ P) (Force.addContext (P::Ξ) Q)
  have nv' := num i (num b nv)
  have result := use (Force.comp c i) 0 v.succ (num i nk) nv'
    (get (.tail _ List.mem_cons_self)) (extra Q (extra P graph)) (get List.mem_cons_self)
  have bound : Strong.Pf Ξ Q (2^224) := lt.enlarge (by decide) le_rfl
  exact Strong.pad ((result.inlineProof (Strong.extra P bound)).inlineProof val) (by omega)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end
