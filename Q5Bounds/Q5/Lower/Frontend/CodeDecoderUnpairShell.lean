import Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

/-! # Pairing from an exhibited square and sum witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename depth_ex)
open CodeInduction
open private Line.rename_and Line.rename_pair Line.rename_prod Line.rename_plus Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddSeed
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {i j x y z t u X B : Fin n} {p q : HF.Formula n}

theorem fromLower (nx : Pf Γ (number x) d) (ny : Pf Γ (number y) d)
    (lt : Pf Γ (.mem x y) d) (m : Pf Γ (prodF y y t) d)
    (s : Pf Γ (plus t x z) d) : Pf Γ (hit z) (d+145) := by
  have w : Build Γ (ex (andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ))) K (d+36) := by
    refine Build.one (d:=d+24) t ?_
    rw [Line.rename_and,Line.rename_prod,Line.rename_plus]
    exact fun sm => ((done m).and (done s) sm).enlarge le_rfl (by omega)
  have a : Build Γ (lower x y z) K (d+60) :=
    fun sm => ((done lt).and w sm).enlarge le_rfl (by omega)
  have f : Pf Γ (pairF x y z) (d+73) :=
    left (p:=lower x y z) (q:=upper x y z) (a (by rw [price,lowerDepth]; decide))
      (by rw [lowerDepth]; decide) (by rw [upperDepth]; decide)
  exact cover (pad nx (by omega)) (pad ny (by omega)) f

theorem fromUpper (nx : Pf Γ (number x) d) (ny : Pf Γ (number y) d)
    (ge : Pf Γ (.imp (.mem x y) .bot) d) (m : Pf Γ (prodF x x t) d)
    (s : Pf Γ (plus t x u) d) (r : Pf Γ (plus u y z) d) : Pf Γ (hit z) (d+170) := by
  have w : Build Γ (ex (ex (andF (prodF x.succ.succ x.succ.succ 1)
      (andF (plus 1 x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ))))) K (d+72) := by
    refine Build.two (d:=d+48) t u ?_
    rw [Line.rename_and,Line.rename_prod,Line.rename_and,Line.rename_plus,Line.rename_plus]
    exact fun sm => ((done m).and ((done s).and (done r)) sm).enlarge le_rfl (by omega)
  have a : Build Γ (upper x y z) K (d+96) :=
    fun sm => ((done ge).and w sm).enlarge le_rfl (by omega)
  have f : Pf Γ (pairF x y z) (d+98) :=
    right (p:=lower x y z) (q:=upper x y z) (a (by rw [price,upperDepth]; decide))
      (by rw [lowerDepth]; decide) (by rw [upperDepth]; decide)
  exact cover (pad nx (by omega)) (pad ny (by omega)) f

open GroundMatrix.Terms
open private CodeInduction.Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

def first : HF.Formula 0 := .all (.imp (empty 0) (hit 0))
def nextF : HF.Formula 0 := .all (.all (.imp (successor 1 0) ((hit 1).imp (hit 0))))

private theorem seedAt (q : HF.Formula 2) (h : Order.closed n (universals 0 2 q) ∈ Γ)
    (small : depth q ≤ 160) (z : Fin n) : Pf Γ (rename (fun _ => z) q) 4 :=
  Deriv.specialiseBlock (n:=0) (m:=2) (p:=q) (ρ:=Fin.elim0) (d:=0)
    (get h) (fun _ => z) (fun i => i.elim0)
    (by unfold price K GroundMatrix.Terms.Addition.cap; omega)

theorem freshLaw {u : HF.Formula 0} (t : Order.closed n u ∈ Γ) :
    Order.closed (n+1) u ∈ Γ.map (rename Fin.succ) := by
  have e := List.mem_map_of_mem (f:=rename Fin.succ) t
  unfold Order.closed at e ⊢
  rw [CodeInduction.Line.rename_comp,show (Fin.succ ∘ Fin.elim0 : Fin 0 → Fin (n+1)) = Fin.elim0
    from funext (fun i => i.elim0)] at e
  exact e

theorem zero (E : Env Γ) (a : Order.closed n Addition.seedF ∈ Γ)
    (b : Order.closed n Multiplication.seedF ∈ Γ) (e : Pf Γ (empty z) 0) :
    Pf Γ (hit z) 332 := by
  have l : Pf Γ (.imp (number z) (.imp (empty z) (plus z z z))) 4 :=
    seedAt (.imp (number 1) (.imp (empty 0) (plus 1 0 1))) a (of_decide_eq_true rfl) z
  have r : Pf Γ (.imp (number z) (.imp (empty z) (prodF z z z))) 4 :=
    seedAt (.imp (number 1) (.imp (empty 0) (prodF 1 0 0))) b (of_decide_eq_true rfl) z
  have no : Pf Γ (.imp (.mem z z) .bot) 162 :=
    (e.allE z).enlarge (of_decide_eq_true rfl) (by decide)
  have nz := E.zero e
  have h := ap (ap l nz) e
  exact fromUpper (d:=162) (pad nz (by decide)) (pad nz (by decide)) no (ap (ap r nz) e) h h

open private Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem renameHit {m} (f : Fin n → Fin m) (i : Fin n) : rename f (hit i) = hit (f i) := by
  rw [hit,Line.rename_ex,Line.rename_ex,components,Line.rename_and,Line.rename_number,
    Line.rename_and,Line.rename_number,Line.rename_pair]
  rfl

theorem beginAt (E : Env Γ) (a : Order.closed n Addition.seedF ∈ Γ)
    (b : Order.closed n Multiplication.seedF ∈ Γ) : Pf Γ (Order.closed n first) 338 := by
  let t := empty (0 : Fin (n+1))
  have p := zero (z:=0) (E.next t) (.tail _ (freshLaw a)) (.tail _ (freshLaw b))
    (get List.mem_cons_self)
  rw [Order.closed,first,rename,rename,renameHit]
  apply p.impI.allI.enlarge _ le_rfl
  simp only [t,price,depth,hitDepth]
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
end
