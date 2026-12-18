import Q5Bounds.Q5.Lower.Frontend.CodeRowReportGuard
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedCap

/-! # A strict guard with a computed right endpoint

Retain the graph of the right endpoint with its output slot open.
The comparison introduces a fresh positive difference. Neither that
difference nor its successor occurs in the expression for the bound.
Specializing the right graph at the value already computed therefore
requires only weakening, even for a composite bound. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf pad get extra)
open Values (carry)
open GraphKit (depth depth_ex depth_and depth_rename)
open SetArithmetic (rename)
open MP.Witness.Reach (Base)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y i t : Fin n} {Q : HF.Formula (n+1)}

def upSlot (f : Fin n → Fin m) : Fin (n+1) → Fin (m+1) := Fin.cases (0 : Fin (m+1)) (Fin.succ ∘ f)

def ltGraph (x : Fin n) (Q : HF.Formula (n+1)) :=
  cmp x (rename (upSlot Fin.succ) Q)

theorem ltGraphMap (f : Fin n → Fin m) (x : Fin n) (Q : HF.Formula (n+1)) :
    rename f (ltGraph x Q) = ltGraph (f x) (rename (upSlot f) Q) := by
  simp only [ltGraph,cmp,Line.rename_ex,Line.rename_and,Line.rename_number,
    addSMap,Line.rename_comp]
  have e : upSlot (upSlot f) ∘ upSlot Fin.succ = upSlot Fin.succ ∘ upSlot f :=
    funext (Fin.cases rfl fun _ => rfl)
  change cmp (f x) (rename (upSlot (upSlot f) ∘ upSlot Fin.succ) Q) = _
  rw [e]
  rfl

theorem ltGraphDepth (x : Fin n) (Q : HF.Formula (n+1)) :
    depth (ltGraph x Q) ≤ max 200 (depth Q) + 12 := by
  have r : depth (addS x.succ.succ 1 0) ≤ 200 := by
    simp only [addS,depth_ex,depth_and,Unpair.plusDepth]
    exact of_decide_eq_true rfl
  rw [ltGraph,cmp,depth_ex,depth_and,depth_ex,depth_and,AddAdvance.numDepth,depth_rename]
  omega

theorem ltGraphSize (x : Fin n) (sm : depth Q ≤ 1800) : depth (ltGraph x Q) ≤ 2000 :=
  (ltGraphDepth x Q).trans (by omega)

theorem namedMap {f : Fin n → Fin m} (j : Force.extend f Γ Δ)
    (w : Pf Γ (rename (atSlot y) Q) d) :
    Pf Δ (rename (atSlot (f y)) (rename (upSlot f) Q)) d := by
  have h := carry j w
  have e : atSlot (f y) ∘ upSlot f = f ∘ atSlot y := funext (Fin.cases rfl fun _ => rfl)
  rw [Line.rename_comp,e]
  rwa [Line.rename_comp] at h

/- Open the comparison at the largest depth used by a scan. Shorter
expressions use the same derivation with weakened depth bounds. -/
namespace Cap.Scan
open CodeInduction.ForcedFinish
variable {e : Nat}

private theorem space {P : HF.Formula n} (h : depth P ≤ 12340) : price P + 64 ≤ AddSeed.K := by
  unfold price AddSeed.K GroundMatrix.Terms.Addition.cap
  omega

theorem priced {P : HF.Formula n} (h : depth P ≤ 12340) : price P ≤ AddSeed.K :=
  (Nat.le_add_right _ 64).trans (space h)

theorem takeOne {P Q : HF.Formula (n+1)} {T : HF.Formula n} (h : Pf Γ (ex (andF P Q)) d)
    (sm : depth (ex (andF P Q)) ≤ 12340) (st : depth T ≤ 12340)
    (use : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ P 24 → Pf Δ Q 24 → Pf Δ (rename Fin.succ T) e) :
    Pf Γ T (max d e+48) := by
  let p := andF P Q
  have g : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have f := priced (P:=p) (by unfold p; rw [depth_ex] at sm; omega)
  have a := use (Values.bind Γ p) (g.left f) (g.right f)
  exact pad (h.exE (q:=T) a (space sm) (space st)) (by omega)

theorem takeTwo {P Q R : HF.Formula (n+2)} {T : HF.Formula n}
    (h : Pf Γ (ex (ex (andF P (andF Q R)))) d)
    (sm : depth (ex (ex (andF P (andF Q R)))) ≤ 12340) (st : depth T ≤ 12340)
    (use : ∀ {Δ : List (HF.Formula (n+2))}, Force.extend (Prepared.shiftSlots n 2) Γ Δ →
      Pf Δ P 24 → Pf Δ Q 48 → Pf Δ R 48 →
      Pf Δ (rename (Prepared.shiftSlots n 2) T) e) :
    Pf Γ T (max d (e+96)+3) := by
  let h₀ := andF P (andF Q R)
  have g : Pf (h₀ :: Γ.map (rename (Prepared.shiftSlots n 2))) h₀ 0 := get List.mem_cons_self
  refine Prepared.openBlock (n:=n) (m:=2) (u:=h₀) (v:=T) h ?_
    (space sm) (space st)
  rw [depth_ex,depth_ex] at sm
  have b := priced (P:=andF P (andF Q R)) (by omega)
  rw [depth_and] at sm
  have c := priced (P:=andF Q R) (by omega)
  rw [depth_and] at sm
  exact use (fun _ i => .tail _ (List.mem_map_of_mem i)) (g.left b) ((g.right b).left c)
    ((g.right b).right c)

theorem ltGraphSize (x : Fin n) (sm : depth Q ≤ 12328) : depth (ltGraph x Q) ≤ 12340 :=
  (ltGraphDepth x Q).trans (by omega)

private theorem finishGraph (A : Commutative.Facts Γ)
    (ni : Pf Γ (number i) 24) (s : Pf Γ (successor i t) 24)
    (a : Pf Γ (plus x t y) 24) (w : Pf Γ (rename (atSlot y) Q) d) (sm : depth Q ≤ 12328) :
    Pf Γ (ltGraph x Q) (max 132 d + 72) := by
  have h : Build Γ (ltGraph x Q) AddSeed.K (max 132 d + 72) := by
    refine Build.one (d:=max 132 d+60) i ?_
    rw [Line.rename_and,Line.rename_number,Line.rename_ex,Line.rename_and,addSMap]
    intro cost
    apply Deriv.enlarge _ le_rfl (show max 24 (max 132 d+36)+24 ≤ max 132 d+60 by omega)
    refine Build.and (e:=max 132 d+36) (done ni) ?_ cost
    apply Build.one (d:=max 132 d+24) y
    have g : (atSlot y ∘ upSlot (atSlot i)) ∘ upSlot Fin.succ = atSlot y :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [Line.rename_and,addSMap,Line.rename_comp,Line.rename_comp]
    change Build Γ (andF (addS x i y)
      (rename ((atSlot y ∘ upSlot (atSlot i)) ∘ upSlot Fin.succ) Q)) _ _
    rw [g]
    exact (done (addMake A.data.basis.env s a)).and (done w)
  exact h (priced (ltGraphSize x sm))

theorem cmpFromGraph (A : Commutative.Facts Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (lt : Pf Γ (.mem x y) 48) (w : Pf Γ (rename (atSlot y) Q) d) (sm : depth Q ≤ 12328) :
    Pf Γ (ltGraph x Q) (d+67000) := by
  have a := Difference.forward A.data A.difference nx ny lt
  have l := Difference.gapSize x y
  have u := ltGraphSize x sm
  unfold Difference.gap Difference.tail at a l
  refine pad (takeOne (T:=ltGraph x Q) (e:=d+400) a (l.trans (by decide)) u ?_) (by omega)
  intro Δ i ni h
  rw [ltGraphMap]
  have sm' : depth (rename (upSlot Fin.succ) Q) ≤ 12328 := by rw [depth_rename]; exact sm
  rw [depth_ex,depth_and] at l
  refine pad (takeOne (T:=ltGraph x.succ (rename (upSlot Fin.succ) Q)) (e:=max 132 d+72)
    h (by omega) (ltGraphSize _ sm') ?_) (by omega)
  intro Θ j s p
  rw [ltGraphMap]
  exact finishGraph (i:=1) (t:=0) (y:=y.succ.succ) (A.map (Force.comp i j))
    (Values.num j ni) s p (namedMap j (namedMap i w)) (by rw [depth_rename]; exact sm')

end Cap.Scan

theorem cmpFromGraph (A : Commutative.Facts Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (lt : Pf Γ (.mem x y) 48) (w : Pf Γ (rename (atSlot y) Q) d) (sm : depth Q ≤ 1800) :
    Pf Γ (ltGraph x Q) (d+67000) :=
  Cap.Scan.cmpFromGraph A nx ny lt w (sm.trans (by decide))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
