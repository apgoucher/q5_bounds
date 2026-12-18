import Q5Bounds.Q5.Lower.Frontend.CodeRowTermVariable

/-! # The terminal term equation for a variable

The output is either the unique live lookup value, or the empty
default if there is no such unique value.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (tagged numeralF pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad get ap extra carry fit room bind)
open GuardRewrite (Bi)
open GuardRewrite.Lookup (raw original originalOnly originalDepth originalOnlyDepth tripleDepth rawDepth)
open DecoderLookup (iffF iffDepth child childDepth)
open HistoryAgreement.Graph (Ground originalView originalViewDepth)
open MP.Witness.Reach (Base)
open private Line.rename_and Line.rename_or Line.rename_comp Line.rename_number Line.rename_ex
  Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e i j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U L T x y z a b r s σ τ u v : Fin n}

open private soleMap from Q5Bounds.Q5.Lower.Frontend.CodeRowTermTableMap

def terminal (U σ a x : Fin n) := andF (.mem x U) (choice U σ a x)

theorem terminalShort (U σ a x : Fin n) : depth (terminal U σ a x) ≤ 510 := by
  have := choiceShort U σ a x
  rw [terminal,depth_and,depth]
  omega

theorem terminalMap (f : Fin n → Fin m) (U σ a x : Fin n) :
    rename f (terminal U σ a x) = terminal (f U) (f σ) (f a) (f x) := by
  simp only [terminal,choice,Line.rename_and,Line.rename_or,Line.rename_ex,rename,soleMap]
  rfl

private theorem fromView (h : Pf Γ (originalView U σ a x) (2^229+25))
    (none : Pf Γ ((hasChild a).imp .bot) (2^227)) : Pf Γ (terminal U σ a x) (2^230+24) :=
  (h.left (fit ((originalViewDepth ..).trans (by decide)))).andI (viewToChoice h none)
    (fit ((terminalShort ..).trans (by decide)))

private theorem toView (h : Pf Γ (terminal U σ a x) 0)
    (none : Pf Γ ((hasChild a).imp .bot) (2^227)) : Pf Γ (originalView U σ a x) (2^228) := by
  have r := fit ((terminalShort U σ a x).trans (by decide))
  have t : Trail.Fits Γ (originalView U σ a x) (2^227+24+2+24) :=
    (Trail.done (h.left r)).and (((Trail.done none).and (Trail.done (h.right r))).right _)
  exact pad (t ((originalViewDepth ..).trans (by decide))) (by decide)

private theorem atTable (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (ta : Pf Γ (tagged i a r) 0) (hi : i ≤ 1)
    (tb : Pf Γ (GuardRewrite.Lookup.table L U) 512) (x : Fin n) :
    Pf Γ (iffF (tripleF T a σ x) (terminal U σ a x)) (2^230+128) := by
  have eq := equation A G tb h live na x
  have sz : price (iffF (tripleF T a σ x) (originalView U σ a x)) ≤ Strong.K := by
    apply fit
    rw [iffDepth,tripleDepth]
    have := originalViewDepth U σ a x
    omega
  have nt := leaf (Gate.baseContext A G) ta hi
  let p := tripleF T a σ x
  let q := terminal U σ a x
  have c : Pf (p::Γ) q (2^230+24) :=
    fromView (ap (extra p (eq.left sz)) (get (d:=0) List.mem_cons_self)) (extra p nt)
  have d : Pf (q::Γ) p (2^229+25) :=
    ap (extra q (eq.right sz)) (toView (get (d:=0) List.mem_cons_self) (extra q nt))
  have sp : depth p = 30 := tripleDepth ..
  have sq : depth q ≤ 510 := terminalShort ..
  have v : Pf Γ (p.imp q) (2^230+26) :=
    c.impI.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  have w : Pf Γ (q.imp p) (2^229+27) :=
    d.impI.enlarge (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  exact pad (v.andI w (fit (by change depth (andF (p.imp q) (q.imp p)) ≤ _; rw [depth_and,depth,depth]; omega))) (by decide)

abbrev variableCost := 2^230+128+2^227

theorem variableEquation (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (ta : Pf Γ (tagged i a r) 0) (hi : i ≤ 1)
    (x : Fin n) :
    Pf Γ (iffF (tripleF T a σ x) (terminal U σ a x)) variableCost := by
  have w : LookupRules := ⟨fun g a h => readLookup g a h,
    fun g a b u v h => writeLookup g a b u v h⟩
  refine withLookup (d:=2^230+128) w G ?_ ?_
  · rw [iffDepth,tripleDepth]
    have := terminalShort U σ a x
    omega
  intro m Δ f e L tb
  have h' := carry e h
  rw [Line.rename_comp,SetArithmetic.two_map] at h'
  rw [iffF,Line.rename_and,rename,rename,tripleMap,terminalMap]
  exact atTable (A.map e) (G.map e) h' (carry e live) (MP.numMap e na) (MP.Tag.mapTag e ta) hi tb (f x)

theorem variableRoom (T U σ a x : Fin n) :
    price (iffF (tripleF T a σ x) (terminal U σ a x)) ≤ Strong.K := by
  apply fit
  rw [iffDepth,tripleDepth]
  have := terminalShort U σ a x
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
