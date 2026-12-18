import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryScan
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftWeaken
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignTransfer

/-! # Reading a strengthening comparison at depth zero

The two assignments need only agree at the free slots. There is no
bound slot below zero, and the discarded free variable need not match
any new bound variable.
-/
noncomputable section

namespace Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Strong (Pf pad get carry fit ap)
open MP.Witness.Reach (Base)
open MP (sat satDepth satMap)
open Propositional (law)
open Recognize (site)
open Rejection.Trail (Fits done)
open Alignment (oldFree freeMap matching matchingAt matchingSize matchingUse emptyBand takeBoth)

variable {n : Nat} {Γ : List (HF.Formula n)} {U T D N z b y τ x : Fin n}

abbrev compare (formula : Bool) (U T D N z b y : Fin n) :=
  matching false formula U T D N z b y

def AtZero (Γ : List (HF.Formula n)) (U T D N b y : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ z, Pf Δ (number z) 0 → Pf Δ (empty z) 0 →
    Pf Δ (compare true (f U) (f T) (f D) (f N) z (f b) (f y)) (2^239)

theorem atDepthZero (e : Pf Γ (empty z) 0)
    (rows : Pf Γ (compare true U T D N z b y) (2^239))
    (live : Pf Γ (.mem x U) 8192) (source : Pf Γ (.mem τ U) 24)
    (m : Pf Γ (oldFree T τ x N) 24)
    (p : Pf Γ (sat U D b τ) 512) : Pf Γ (sat U D y x) (2^240) := by
  have ok : Fits Γ (.imp .bot .bot) 2 :=
    (done (get (Γ:=HF.Formula.bot :: Γ) (d:=0) List.mem_cons_self)).imp
  have both : Pf Γ (matchingAt false U T N z τ x) 8240 :=
    (done source).and ((done live).and ((done m).and ((done (emptyBand e T τ x)).and ok)))
      ((matchingSize false U T N z τ x).trans (by decide : 850 ≤ 2^245))
  have u := matchingUse rows both
  change Pf Γ (law (sat U D b τ) (sat U D y x)) _ at u
  exact pad (ap (u.left (fit (by simp only [depth_and,depth,satDepth]; decide))) p) (by decide)

theorem transfer (A : Base Γ) (rows : AtZero Γ U T D N b y) : Shift Γ U T D N b y x := by
  intro m Δ f j t live source h v
  have k := (DecoderArithmetic.Values.zero (A.map j).facts.data).enlarge
    (show AddSeed.K ≤ Strong.K by decide) le_rfl
  refine pad (takeBoth (Q:=sat (f U) (f D) (f y) (f x)) (d:=2^240)
    k (of_decide_eq_true rfl) (by rw [satDepth]; decide) ?_) (by decide)
  intro Θ l nz ez
  have g := carry l h
  rw [freeMap] at g
  have w := carry l v
  rw [satMap] at w
  rw [satMap]
  exact atDepthZero ez (rows (Force.comp j l) 0 nz ez) (carry l live) (carry l source) g w

theorem fromRows
    (rows : ∀ Δ, Force.extend id hypotheses Δ →
      Rejection.Probe.Tester MatrixEval.RejectPath.Unary.bad Δ loc →
      AtZero Δ (loc (site 2)) (loc (site 4)) (loc (site 3)) 1 0 (loc 10)) :
    FromAll (opened (initial 1) 4) (shifted id) 0 := by
  refine UnderTest.read ?_ assignment
  intro Δ e test
  exact transfer (Rejection.lookupBase.map (Force.comp toRow e)) (rows Δ e test)

end Q5Bounds.Frontend.SetProof.Row.Unary.Weaken
end
