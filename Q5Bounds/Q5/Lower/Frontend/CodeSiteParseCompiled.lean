import Q5Bounds.Q5.Lower.Frontend.CodeSiteParseMultiple
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachModulus

/-! # Passing the common multiple to the literal reach test -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Parse
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Probe.Logic.Finite (Common Nonzero existsCommon)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf get ap pad extra)
open Values (fit room carry bind)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

open Row.MP.Witness.Reach.Pure
open Row.MP.Witness.Reach.Pure.Multiple
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_prod Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private DecoderArithmetic.Path.multipleMap from Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachOpen

open private Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

local macro "rowDepth" : tactic =>
  `(tactic| (simp only [price, Multiple.positive, Multiple.less, Multiple.check, Multiple.row,
    Multiple.eqn, Multiple.mul, Multiple.inc, depth_ex, depth_and, depth,
    Unpair.prodDepth, AddAdvance.succDepth, AddAdvance.numDepth, numeralF, empty]; exact of_decide_eq_true rfl))

private theorem low (A : Base Γ) (h : Pf Γ (less i l) 0) :
    Pf Γ (.mem i l) 160 := by
  refine pad (openTwo (T:=.mem i l) (e:=59) h (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ k a b c
  exact ap ((A.map k).facts.data.basis.env.mem a b) c

private theorem atRow (f : Fin n → Fin m) (i M : Fin n) :
    rename f (Multiple.row i M) = Multiple.row (f i) (f M) := by
  simp only [Multiple.row,eqn,mul,inc,Line.rename_ex,Line.rename_and,Line.rename_number,
    Line.rename_prod,rename]
  rfl

private theorem emit (A : Base Γ) (nx : Pf Γ (number x) 0)
    (s : Pf Γ (successor i j) 0) (p : Pf Γ (prodF j x M) 0) :
    Pf Γ (Multiple.row i M) 158 := by
  let E := A.facts.data.basis.env
  have a : Build Γ (inc i j) AddSeed.K 38 := by
    apply Build.one (d:=26) i
    rw [Line.rename_and,rename]
    exact (done (E.refl i)).and (done s)
  have b : Build Γ (mul i x M) AddSeed.K 86 := by
    apply Build.two (d:=62) j x
    unfold inc
    simp only [Line.rename_and,Line.rename_prod,Line.rename_ex,rename]
    exact a.and ((done (E.refl x)).and (done p))
  have c : Build Γ (eqn i x M) AddSeed.K 122 := by
    apply Build.one (d:=110) M
    unfold mul inc
    simp only [Line.rename_and,Line.rename_prod,Line.rename_ex,rename]
    exact b.and (done (E.refl M))
  have h : Build Γ (Multiple.row i M) AddSeed.K 158 := by
    apply Build.one (d:=146) x
    unfold eqn mul inc
    simp only [Line.rename_and,Line.rename_number,Line.rename_prod,Line.rename_ex,rename]
    exact (done nx).and c
  exact h (by rowDepth)

private theorem pickRow (A : Base Γ) (c : Pf Γ (Common l M) 48)
    (ni : Pf Γ (number i) 0) (lo : Pf Γ (less i l) 0) : Pf Γ (Multiple.row i M) 1900 := by
  let L := HF.Formula.mem i l
  let e := Force.addContext Γ L
  refine pad (Deriv.inlineProof (v:=L) (d:=1300) ?_ (low A lo)) (by decide)
  refine pad (Values.pickSucc (p:=Multiple.row i M) (e:=1200) (A.map e).facts.data
    (pad (extra L ni) (by decide)) (by rowDepth) ?_) (by decide)
  intro m Δ f k j _ t
  rw [atRow]
  let S := successor (f i) j
  let u := Force.addContext Δ S
  let h := Force.comp k u
  have cc := carry (Force.comp e h) c
  rw [Common.map] at cc
  have il : Pf (S::Δ) (.mem (f i) (f l)) 0 :=
    carry h (get (Γ:=L::Γ) (p:=L) List.mem_cons_self)
  have sj : Pf (S::Δ) S 0 := get List.mem_cons_self
  have div := Common.hit cc (Values.num (Force.comp e h) (pad ni (by decide))) il sj
  refine pad (Deriv.inlineProof (v:=S) (d:=940) ?_ t) (by decide)
  refine pad (divOpen (q:=Multiple.row (f i) (f M)) (e:=158) div (by rowDepth) ?_) (by decide)
  intro r Θ g ext x nx prod
  rw [atRow]
  exact emit (A.map (Force.comp (Force.comp e h) ext)) nx (Values.succMap ext sj) prod

private theorem pos (A : Base Γ) (nz : Pf Γ (Nonzero M) 48) : Pf Γ (Multiple.positive M) 144 := by
  refine useSlot (p:=Multiple.positive M) (e:=96) nz (of_decide_eq_true rfl) (by rowDepth) ?_
  intro Δ k v
  simp only [Multiple.positive,Line.rename_ex,Line.rename_and,Line.rename_num,rename]
  have eq := (A.map k).facts.data.basis.env.refl M.succ
  have h : Build Δ (Multiple.positive M.succ) AddSeed.K 96 := by
    apply Build.two (d:=72) 0 M.succ
    rw [Line.rename_and,Line.rename_num,Line.rename_and,rename,rename,numeralF]
    exact (done (v.left (of_decide_eq_true rfl))).and
      ((done eq).and (done (v.right (of_decide_eq_true rfl))))
  exact h (by rowDepth)

theorem packed (A : Base Γ) (nz : Pf Γ (Nonzero M) 48) (c : Pf Γ (Common l M) 48) :
    Pf Γ (DecoderArithmetic.Path.multiple l M) 1932 := by
  let N := number (0 : Fin (n+1))
  let L := less 0 l.succ
  let e := Force.comp (bind Γ N) (Force.addContext _ L)
  have cc := carry e c
  rw [Common.map] at cc
  have t := pickRow (i:=0) (A.map e) cc (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have w : Pf Γ (check l M) 1908 := t.impI.impI.allI.enlarge (by unfold L N; rowDepth) le_rfl
  exact (pos A nz).andI w (by rowDepth)

end Q5Bounds.Frontend.SetProof.Prepared.Parse
end
