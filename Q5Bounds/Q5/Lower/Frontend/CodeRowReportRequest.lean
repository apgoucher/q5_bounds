import Q5Bounds.Q5.Lower.Frontend.CodeRowReportShared

/-! # Opening the registered root-pair test at its actual input

The request relation binds its own witnesses for the request, root,
and output. Move the pair graph along the three resulting equalities
before passing it to the path search. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o L Z X D M h : Fin n}

open DecoderArithmetic
open AddSeed (Pf get ap extra pad K)
open Values (carry room fit)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_plus from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

open Source.Forcing.Arithmetic.Test (pairF)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (openTwo pairChange)
open private Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {r' : Fin n} {P : HF.Formula n}

def requestRow (r X : Fin n) := ex (andF (number 0) (pairF 0 r.succ X.succ))

theorem rowSize (r X : Fin n) : depth (requestRow r X) ≤ 2000 := by
  rw [requestRow,depth_ex,depth_and,MP.Tag.size,AddAdvance.numDepth]
  decide

theorem rowMap (f : Fin n → Fin m) (r X : Fin n) :
    rename f (requestRow r X) = requestRow (f r) (f X) := by
  rw [requestRow,Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_pair]
  rfl

theorem requestMini (A : Base Γ) (a : Probe.LineData Γ X r r' i h k v) :
    Pf Γ (requestRow r X) 6000 := by
  let core : HF.Formula (n+4) :=
    andF (.eq 1 3) (andF (.eq 0 r.succ.succ.succ.succ) (pairF 1 0 2))
  let body : HF.Formula (n+2) := andF (.eq 0 X.succ.succ) (ex (ex core))
  have m : Pf Γ (ex (andF (number 0) (ex body))) 0 := a.inputPair
  have z : depth (ex (andF (number 0) (ex body))) ≤ 2000 := by
    simp only [body,core,depth_ex,depth_and,MP.Tag.size,AddAdvance.numDepth,depth]
    decide
  refine pad (Probe.read (T:=requestRow r X) (e:=5900) m z (rowSize ..) ?_) (by decide)
  intro Δ e b g
  rw [rowMap]
  rw [depth_ex,depth_and] at z
  refine pad (Probe.read (T:=requestRow r.succ X.succ) (e:=5800) g (show depth (ex body) ≤ 2000 by omega)
    (rowSize ..) ?_) (by decide)
  intro Θ j o t
  rw [rowMap]
  unfold body at z
  rw [depth_ex,depth_and] at z
  refine pad (openTwo (T:=requestRow r.succ.succ X.succ.succ) (e:=5600)
    t (show depth (ex (ex core)) ≤ 2000 by omega) (rowSize ..) ?_) (by decide)
  intro Ξ l left right graph
  rw [rowMap]
  have B := A.map (Force.comp e (Force.comp j l))
  have eo : Pf Ξ (.eq 2 X.succ.succ.succ.succ) 24 := carry l o
  have nb : Pf Ξ (number 3) 24 := Values.num (Force.comp j l) b
  have u := pairChange (x:=1) (y:=0) (z:=2) (i:=3) (j:=r.succ.succ.succ.succ)
    (w:=X.succ.succ.succ.succ) (d:=48) B (pad left (by decide)) right
    (pad eo (by decide)) graph
  have t : Build Ξ (requestRow r.succ.succ.succ.succ X.succ.succ.succ.succ) AddSeed.K 5084 := by
    apply Build.one (d:=5072) 3
    rw [Line.rename_and,Line.rename_number,Line.rename_pair]
    exact (DecoderArithmetic.done nb).and (DecoderArithmetic.done u)
  exact pad (t (fit ((rowSize ..).trans (by decide)))) (by decide)

theorem requestOpen (A : Base Γ) (a : Probe.LineData Γ X r r' i h k v) (s : depth P ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ b, Pf Δ (number b) 0 → Pf Δ (pairF b (f r) (f X)) 0 →
        Strong.Pf Δ (rename f P) d) : Strong.Pf Γ P (d+2^230) := by
  let N := number (0 : Fin (n+1))
  let R := pairF 0 r.succ X.succ
  let T := andF N R
  let Δ := T :: Γ.map (rename Fin.succ)
  have e := Force.comp (Values.bind Γ T)
    (Force.comp (Force.addContext Δ N) (Force.addContext (N :: Δ) R))
  have t := body e 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have p : Strong.Pf Δ T 0 := Strong.get List.mem_cons_self
  have g : price T ≤ Strong.K := by
    simp only [T,N,R,price,depth_and,MP.Tag.size,AddAdvance.numDepth]
    decide
  have q : Strong.Pf Δ (rename Fin.succ P) (24+(24+d)) :=
    (t.inlineProof (Strong.extra N (p.right g))).inlineProof (p.left g)
  have u : Strong.Pf Γ (ex T) 6000 := (requestMini A a).enlarge (by decide) le_rfl
  exact Strong.pad (u.exE (q:=P) q (Strong.room ((rowSize r X).trans (by decide)))
    (by unfold price Strong.K;omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
