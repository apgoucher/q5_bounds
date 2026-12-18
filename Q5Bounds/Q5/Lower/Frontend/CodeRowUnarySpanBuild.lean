import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySpan
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingBuild

/-! # A single radius meeting all three guards of the unary checker

Take the successor of a maximum of the sum, substitution and arity. The
maximum is taken before the bounded search chooses its limit.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Logic.Special.Counter (Span withSpan)
open MP.Witness.Reach (Base)
open Strong (Pf pad extra)
open Source.Forcing.Arithmetic.Test (numeralF)
open DecoderArithmetic.Values (num carry)
open DecoderArithmetic.Unpair (before)
open SetArithmetic (rename)
open private Line.rename_or from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {R z i a x y v d : Fin n}

private theorem fitRadius (A : Base Γ)
    (na : AddSeed.Pf Γ (number a) 0)
    (nv : AddSeed.Pf Γ (number v) 0)
    (nd : AddSeed.Pf Γ (number d) 0)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ R, AddSeed.Pf Δ (number R) 0 →
      AddSeed.Pf Δ (.mem (f a) R) 48 →
      AddSeed.Pf Δ (.mem (f v) R) 48 →
      AddSeed.Pf Δ (.mem (f d) R) 48 → Pf Δ .bot e) :
    Pf Γ .bot (e + 2^227) := by
  let xs := [a,v,d]
  have nums : ∀ x ∈ xs, AddSeed.Pf Γ (number x) 0 := by
    intro x h
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> assumption
  refine pad (Trail.maximum (d:=e+2^226+2^224) (Q:=.bot) A xs na nums (of_decide_eq_true rfl) ?_)
    (by change e+2^226+2^224+6000*3 ≤ e+2^227;omega)
  intro Δ j M nm bound
  refine pad (Trail.nextNumber (d:=e+3*(2^224+2^223+1000)) (Q:=.bot) (A.map j) nm
    (of_decide_eq_true rfl) ?_) (by omega)
  intro m Θ f k R nn succ
  have below : ∀ x ∈ xs, Pf Θ (.mem (f x) R) (2^224+2^223+1000) := by
    intro x hx
    have b := carry k (bound x hx)
    unfold before at b
    rw [Line.rename_or,rename,rename] at b
    have p := AddSeed.ap (AddAdvance.successorTest (AddSeed.pad succ (by decide)) (f x)).2 b
    exact p.enlarge (show AddSeed.K ≤ Strong.K by decide) (by simp only [xs,List.length_cons,List.length_nil]; decide)
  let P := HF.Formula.mem (f a) R
  let V := HF.Formula.mem (f v) R
  let D := HF.Formula.mem (f d) R
  have i := Force.comp (Force.addContext Θ P)
    (Force.comp (Force.addContext (P :: Θ) V) (Force.addContext (V :: P :: Θ) D))
  have h := use (Force.comp (Force.comp j k) i) R (num i nn)
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self))
    (AddSeed.get List.mem_cons_self)
  have r := ((h.inlineProof (extra V (extra P (below d (by simp [xs]))))).inlineProof
    (extra P (below v (by simp [xs])))).inlineProof (below a (by simp [xs]))
  exact pad r (by omega)

private theorem beyond (A : Base Γ) (w : Span Γ R z i a x y)
    (nv : AddSeed.Pf Γ (number v) 0)
    (nd : AddSeed.Pf Γ (number d) 0)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ r, AddSeed.Pf Δ (number r) 0 →
      Wide Δ r (f z) (f i) (f a) (f x) (f y) (f v) (f d) → Pf Δ .bot e) :
    Pf Γ .bot (e + 2^227 + 512) := by
  have t := Force.addContext Γ (number a)
  have out : Pf (number a :: Γ) .bot (e + 2^227) := by
    refine fitRadius (A.map t) (a:=a) (AddSeed.get List.mem_cons_self) (num t nv) (num t nd) ?_
    intro m Δ f k r nr hit term count
    have j := Force.comp t k
    have u := w.map j
    exact use j r nr ⟨⟨AddSeed.pad nr (by decide),u.nz,u.nx,u.ny,u.ni,u.na,
      u.zero,u.first,u.last,hit⟩,AddSeed.pad (num j nv) (by decide),
      AddSeed.pad (num j nd) (by decide),term,count⟩
  exact pad (out.inlineProof (w.na.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)) (by omega)

theorem withWide (A : Base Γ)
    (nz : AddSeed.Pf Γ (number z) 512) (ez : AddSeed.Pf Γ (numeralF z 0) 24)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (nv : AddSeed.Pf Γ (number v) 0) (nd : Pf Γ (number d) 512)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ r i a, AddSeed.Pf Δ (number r) 0 →
      Wide Δ r (f z) i a (f x) (f y) (f v) (f d) → Pf Δ .bot e) :
    Pf Γ .bot (e + 2^228) := by
  let X := number x
  let Y := number y
  let D := number d
  have j := Force.comp (Force.addContext Γ X)
    (Force.comp (Force.addContext (X :: Γ) Y) (Force.addContext (Y :: X :: Γ) D))
  have out : Pf (D :: Y :: X :: Γ) .bot (e+2^227+512+9000) := by
    refine withSpan (x:=x) (y:=y) (z:=z) (A.map j) (num j nz)
      (AddSeed.extra D (AddSeed.extra Y (AddSeed.extra X ez)))
      (AddSeed.get (.tail _ (.tail _ List.mem_cons_self))) (AddSeed.get (.tail _ List.mem_cons_self)) ?_
    intro m Δ f k r i a _ w
    have t := Force.comp j k
    refine beyond (A.map t) w (num t nv) (num k (x:=d) (AddSeed.get List.mem_cons_self)) ?_
    intro l Ξ g h R nR b
    exact use (Force.comp t h) R (g i) (g a) nR b
  exact pad (((out.inlineProof (extra Y (extra X nd))).inlineProof (extra X ny)).inlineProof nx)
    (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
