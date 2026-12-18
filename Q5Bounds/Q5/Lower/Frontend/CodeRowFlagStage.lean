import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagRow
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailChild

/-! # Reading and writing a flag at a bounded decoder stage

Only two open arithmetic comparisons depend on the current register
assignment. The bound and the quotient binder are handled once for
the root, the scan point and every child.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (modulus modulusMap)
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename two three)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_prod Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {a l i s M u z q v D L : Fin n}
open Q5Bounds.Theory YesMetaZFC.Logic FirstOrder
open MatrixEval (P E)
open MatrixEval.RejectPath (flag)
open Trail (Stage Small)
open Item1SchemaChallenge (sig)
open Strong (Pf get pad bind)
open MP.Witness.Reach (sizes)
variable {B : SortContext sig} {t : Stage B m} {ρ : Fin m → Fin n} {k : Nat}

def index (k : Nat) : E :=
  MatrixEval.Coding.pair (.lit 0) (MatrixEval.Coding.pair (.var k)
    (MatrixEval.Coding.pair (.lit 0) (.lit 0)))

def low (k : Nat) : P := .lt (index k) (.var 2)

open MatrixEval.Table (plus times one) in
def equality (k : Nat) : P :=
  .eq (.var 3) (plus (times (.var 11) (plus (times (.var 4) (plus (index k) one)) one)) one)

def body (t : Stage B m) (ρ : Fin m → Fin n) (k : Nat) :=
  (t.push 11).view (Fin.cases 0 (Fin.succ ∘ ρ)) (equality k)

def below (L : Fin n) (P : HF.Formula (n+1)) :=
  ex (andF (number 0) (andF (Probe.ltAt 0 L.succ) P))

theorem shape (lim : t.Limit ρ L) (k : Nat) :
    t.view ρ (flag k) = andF (t.view ρ (low k)) (below L (body t ρ k)) := by
  have h : t.Limit (Fin.succ ∘ ρ) L.succ := by
    obtain ⟨i,a,rfl⟩ := lim
    exact ⟨i,a,rfl⟩
  let g := SetArithmetic.formula ArithmeticPath.canonical t.slots.bind
    (RawEndpoint.lt MatrixEval.Limited.top (MatrixEval.shift t.lim))
  let p := compiled (t.push 11).slots (t.push 11).lim (t.push 11).reg (equality k)
  change andF (t.view ρ (low k)) (rename ρ (ex (andF (number 0) (andF g p)))) = _
  rw [Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_and]
  have e : rename (Fin.cases 0 (Fin.succ ∘ ρ)) g = Probe.ltAt 0 L.succ := h.belowEq 0
  rw [e]
  rfl

theorem flagSize (a : Trail.Prepared t) (ρ : Fin m → Fin n) (k : Nat) :
    depth (t.view ρ (flag k)) ≤ 2^50 := by
  have y : Line.ScreenDepth.cost (flag k) = Line.ScreenDepth.cost (flag 5) := by rfl
  apply (a.bound ρ (flag k)).trans
  rw [y]
  decide +kernel

private theorem room {p : HF.Formula n} (h : depth p ≤ 2^50) : price p + 64 ≤ Strong.K := by
  unfold price Strong.K; omega

private theorem fit {p : HF.Formula n} (h : depth p ≤ 2^50) : price p ≤ Strong.K :=
  (Nat.le_add_right _ 64).trans (room h)

/-- Both conversions use exactly the same witness in the new binder. -/
theorem transport {P Q : HF.Formula (n+1)} (h : Pf Γ (below L P) d)
    (s : depth (below L P) ≤ 2^50) (u : depth (below L Q) ≤ 2^50)
    (go : ∀ {Θ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Θ →
      Small Θ L.succ 0 48 → Pf Θ P 48 → Pf Θ Q e) :
    Pf Γ (below L Q) (max d (max 48 e+60)+48) := by
  let X := Probe.ltAt 0 L.succ
  let F := andF (number 0) (andF X P)
  have g : Pf (F :: Γ.map (rename Fin.succ)) F 0 := get List.mem_cons_self
  have cs : depth F ≤ 2^50 := by change depth (ex F) ≤ _ at s; rw [depth_ex] at s; omega
  have us := u
  unfold below at us
  rw [depth_ex] at us
  change depth (andF (number 0) (andF X Q)) + _ ≤ _ at us
  have t := g.right (fit cs)
  have a : price (andF X P) ≤ Strong.K := by
    unfold F at cs
    rw [depth_and] at cs
    exact fit (by omega)
  have r := t.left a
  have y := pad (g.left (fit cs)) (show 0+24 ≤ 48 by decide)
  have z := go (bind Γ F) ⟨y,r⟩ (t.right a)
  have c := r.andI z (fit (by rw [depth_and] at us; omega))
  have out := y.andI c (fit (by omega))
  exact h.exE (q:=below L Q) (pad (out.exFresh (fit u)) (by omega)) (room s) (room u)

private theorem bounds (g : Trail.Prepared t) (lim : t.Limit ρ L) (k : Nat) :
    depth (below L (body t ρ k)) ≤ 2^50 := by
  have h := flagSize g ρ k
  rw [shape lim,depth_and] at h
  omega

/-- Write the marked point in the report, including the actual register 11
assignment. Each comparison is an open deduction on its own input slots. -/
theorem forward (A : Base Γ) (b : Limit Γ v D L)
    (g : Trail.Prepared t) (lim : t.Limit ρ L)
    (mark : Pf Γ (DecoderArithmetic.Path.point a l M v) 512)
    (test : Pf Γ (DecoderArithmetic.Path.bound a l) 536 → Pf Γ (t.view ρ (low k)) d)
    (eqn : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Small Δ L.succ 0 48 → Pf Δ (result a.succ M.succ v.succ 0) 48 →
      Pf Δ (body t ρ k) d) :
    Pf Γ (t.view ρ (flag k)) (max d (2^224) + 400) := by
  have s := flagSize g ρ k
  rw [shape lim] at s ⊢
  have c := Strong.fit ((sizes a l M v).1.trans (by decide))
  have z := test (mark.left c)
  have h := produce A b (mark.right c)
  have w := transport (P:=result a.succ M.succ v.succ 0) (Q:=body t ρ k) (L:=L) h
    ((rowSize ..).trans (by decide)) (bounds g lim k) eqn
  exact pad (z.andI w (fit s)) (by omega)

/-- Read a flag in the opposite direction. The arithmetic proof may ignore
the extra bound on its quotient, since the path language has no such guard. -/
theorem backward (A : Base Γ)
    (g : Trail.Prepared t) (lim : t.Limit ρ L)
    (h : Pf Γ (t.view ρ (flag k)) 0)
    (test : Pf Γ (t.view ρ (low k)) 24 → Pf Γ (DecoderArithmetic.Path.bound a l) d)
    (eqn : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Small Δ L.succ 0 48 → Pf Δ (body t ρ k) 48 →
      Pf Δ (result a.succ M.succ v.succ 0) d) :
    Pf Γ (DecoderArithmetic.Path.point a l M v) (max d (2^228) + 400) := by
  have s := flagSize g ρ k
  rw [shape lim] at s h
  have z := test (h.left (fit s))
  have w := transport (P:=body t ρ k) (Q:=result a.succ M.succ v.succ 0)
    (L:=L) (h.right (fit s)) (bounds g lim k) ((rowSize ..).trans (by decide)) eqn
  have out := consume (a:=a) (M:=M) (v:=v) (L:=L) A w
  exact pad (z.andI out (Strong.fit ((sizes a l M v).1.trans (by decide)))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
