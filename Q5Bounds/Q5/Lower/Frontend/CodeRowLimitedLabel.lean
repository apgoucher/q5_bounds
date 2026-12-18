import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedGuard
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTag
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailChild
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNative

/-! # Comparing the live tag register to a numeral

The native link reads the tag by one equality and one numeral graph.
The bounded compiler evaluates each side under its own strict bound.
Use the actual tag as both witnesses, since the two bounds are its
successor and the successor numeral. Identifying the register is
independent of the other registers pushed after the tag.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail.Loaded
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open YesMetaZFC.Logic FirstOrder
open MatrixEval (P Arg shift)
open MatrixEval.Limited (numeral)
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_rename depth_ex)
open Source.Forcing.Arithmetic.Test (numeralF)
open MP.Witness.Reach (Base)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d j : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
  {x y k L Z X l D M i h v : Fin n}

open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open Probe (same ltSucc cmp suc)

def litLimit (x : Fin n) (j : Nat) := cmp x (numeralF 0 (j+1))
def isLit (x : Fin n) (j : Nat) := ex (andF (numeralF 0 j) (.eq 0 x.succ))
def rightLit (x : Fin n) (j : Nat) := ex (andF (number 0) (andF (litLimit 0 j)
    (andF (isLit 0 j) (same x.succ 0))))
def label (x : Fin n) (j : Nat) := ex (andF (number 0) (andF (ltSucc 0 x.succ)
    (andF (same x.succ 0) (rightLit 0 j))))

theorem litLimitMap (f : Fin n → Fin m) (x : Fin n) (j : Nat) :
    rename f (litLimit x j) = litLimit (f x) j := by
  rw [litLimit,Probe.cmp,Line.rename_ex,Line.rename_and,Line.rename_number,
    Line.rename_ex,Line.rename_and,Probe.addSMap,Line.rename_num]
  rfl

theorem rightLitMap (f : Fin n → Fin m) (x : Fin n) (j : Nat) :
    rename f (rightLit x j) = rightLit (f x) j := by
  simp only [rightLit,isLit,Probe.same,Line.rename_ex,Line.rename_and,
    Line.rename_number,litLimitMap,Line.rename_num]
  rfl

theorem labelMap (f : Fin n → Fin m) (x : Fin n) (j : Nat) :
    rename f (label x j) = label (f x) j := by
  simp only [label,Probe.same,Line.rename_ex,Line.rename_and,
    Line.rename_number,Probe.ltSuccMap,rightLitMap]
  rfl

private theorem numeralShift (j : Nat) :
    shift (numeral (B:=B) j) = numeral (B:=N::B) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg MatrixEval.Limited.succ ih

theorem labelAt (s : Slots B [] n) (a : Variable B N) (l : Arg B) (ρ : Nat → Arg B)
    (r j : Nat) (t : ρ r = .bvar a) :
    compiled s l ρ (.eq (.var r) (.lit j)) = label (s.bound a) j := by
  simp only [compiled,MatrixEval.Limited.compile,MatrixEval.Limited.compareAt,
    MatrixEval.Limited.exLt,MatrixEval.Limited.bound,MatrixEval.Limited.graph,
    MatrixEval.Limited.wks,MatrixEval.Limited.prev,MatrixEval.Limited.top,t,
    SetArithmetic.formula,Probe.ltExpr]
  change ex (andF (number 0) (andF
    (cmp 0 (SetArithmetic.graph ArithmeticPath.canonical s.bind.bind.up 0
      (MatrixEval.Limited.succ (.bvar (.there (.there a))))))
    (andF (ex (andF (SetArithmetic.graph ArithmeticPath.canonical s.bind.up 0
      (.bvar (.there a))) (SetArithmetic.graph ArithmeticPath.canonical s.bind.up 0 (.bvar .here))))
    (ex (andF (number 0) (andF
      (cmp 0 (SetArithmetic.graph ArithmeticPath.canonical s.bind.bind.bind.up 0
        (shift (shift (numeral (j+1))))))
      (andF (ex (andF (SetArithmetic.graph ArithmeticPath.canonical s.bind.bind.up 0
        (numeral j)) (SetArithmetic.graph ArithmeticPath.canonical s.bind.bind.up 0 (.bvar .here))))
        (ex (andF (SetArithmetic.graph ArithmeticPath.canonical s.bind.bind.up 0 (.bvar (.there .here)))
          (SetArithmetic.graph ArithmeticPath.canonical s.bind.bind.up 0 (.bvar .here))))))))))) = _
  rw [numeralShift,numeralShift,Probe.sucGraph,Probe.varGraph,Probe.varGraph,
    Probe.numGraph,Probe.numGraph,Probe.varGraph,Probe.varGraph]
  rfl

open AddSeed (Pf get pad extra ap)
open Values (carry fit)
open Probe (literalSizeAll)

private theorem litSize (x : Fin n) (j : Nat) (hj : j ≤ 31) :
    depth (litLimit x j) ≤ 2000 := by
  have a := Probe.ltGraphSize x (Q:=numeralF 0 (j+1))
    ((literalSizeAll ..).trans (by omega))
  rw [Probe.ltGraph,Line.rename_num] at a
  exact a

theorem labelSize (x : Fin n) (j : Nat) (hj : j ≤ 31) : depth (label x j) ≤ 2200 := by
  have a : depth (ltSucc (0 : Fin (n+1)) x.succ) ≤ 1000 := by
    have r := depth_rename (SetArithmetic.two 0 x.succ) (ltSucc 0 1)
    rw [Probe.ltSuccMap] at r
    exact r.le.trans (by decide +kernel)
  have b := litSize (0 : Fin (n+2)) j hj
  have c := literalSizeAll (0 : Fin (n+3)) j
  simp only [label,rightLit,isLit,Probe.same,depth_ex,depth_and,AddAdvance.numDepth,depth]
  omega

/-- The literal bound is evaluated at the successor of its value. -/
private theorem litGuard (A : Base Γ) (hj : j ≤ 31) (lit : Pf Γ (numeralF x j) 0)
    (nx : Pf Γ (number x) 512) : Pf Γ (litLimit x j) 70000 := by
  refine pad (Values.pickSucc (p:=litLimit x j) (e:=69000) A.facts.data nx
    ((litSize x j hj).trans (by decide)) ?_) (by decide)
  intro m Δ f i z nz s
  rw [litLimitMap]
  have g := carry i lit
  rw [Line.rename_num] at g
  have b := A.map i
  have h := AddAdvance.selfMember b.facts.data.basis.env (pad s (by decide))
  have w : Pf Δ (numeralF z (j+1)) 60 := by
    have u : Build Δ (numeralF z (j+1)) AddSeed.K 60 := by
      rw [numeralF]
      apply Build.one (d:=48) (f x)
      rw [Line.rename_and,Line.rename_num]
      exact (DecoderArithmetic.done g).and (DecoderArithmetic.done s)
    exact u (fit ((literalSizeAll ..).trans (by omega)))
  let P := HF.Formula.mem (f x) z
  have v : Pf (P :: Δ) (rename (atSlot z) (numeralF 0 (j+1))) 60 := by
    rw [Line.rename_num]
    exact extra P w
  have u := Probe.cmpFromGraph (Q:=numeralF 0 (j+1))
    (b.facts.map (Force.addContext Δ P)) (extra P (Values.num i nx)) (pad (extra P nz) (by decide))
    (get List.mem_cons_self) v ((literalSizeAll ..).trans (by omega))
  rw [Probe.ltGraph,Line.rename_num] at u
  exact pad (u.inlineProof h) (by decide)

private theorem sameSelf (E : AddSeed.Env Γ) (x : Fin n) :
    Build Γ (same x x) AddSeed.K 38 := by
  apply Build.one (d:=26) x
  rw [Line.rename_and]
  exact (DecoderArithmetic.done (E.refl x)).and (DecoderArithmetic.done (E.refl x))

private theorem writeLabel (A : Base Γ) (hj : j ≤ 31)
    (lit : Pf Γ (numeralF x j) 0) (nx : Pf Γ (number x) 512) :
    Pf Γ (label x j) 70168 := by
  have t := Probe.guardProof false A.facts nx (by intro h; contradiction)
  have g := litGuard A hj lit nx
  have E := A.facts.data.basis.env
  have eq := sameSelf E x
  have is : Build Γ (isLit x j) AddSeed.K 38 := by
    apply Build.one (d:=26) x
    rw [Line.rename_and,Line.rename_num]
    exact (DecoderArithmetic.done lit).and (DecoderArithmetic.done (E.refl x))
  have r : Build Γ (rightLit x j) AddSeed.K 70060 := by
    apply Build.one (d:=70048) x
    rw [Line.rename_and,Line.rename_number,Line.rename_and,litLimitMap,Line.rename_and]
    change Build Γ (andF (number x) (andF (litLimit x j) (andF _ _))) _ _
    have w := is.and eq
    have k : rename (atSlot x) (isLit 0 j) = isLit x j := by
      simp only [isLit,Line.rename_ex,Line.rename_and,Line.rename_num]
      rfl
    rw [k]
    exact (DecoderArithmetic.done nx).and ((DecoderArithmetic.done g).and w)
  have p : Build Γ (label x j) AddSeed.K 70144 := by
    apply Build.one (d:=70132) x
    rw [Line.rename_and,Line.rename_number,Line.rename_and,Probe.ltSuccMap,Line.rename_and,rightLitMap]
    exact (DecoderArithmetic.done nx).and ((DecoderArithmetic.done t).and (eq.and r))
  exact pad (p (fit ((labelSize x j hj).trans (by decide)))) (by decide)

private theorem literalFromTag (A : Base Γ) (hj : j ≤ 31)
    (t : Pf Γ (Native.tag k j) 0) : Pf Γ (numeralF k j) 10000 := by
  have sz : depth (Native.tag k j) ≤ 2000 := by
    have e := literalSizeAll (0 : Fin (n+1)) j
    simp only [Native.tag,depth_ex,depth_and,depth]
    omega
  refine pad (Probe.read (T:=numeralF k j) (e:=9000) t sz
    ((literalSizeAll ..).trans (by omega)) ?_) (by decide)
  intro Δ i a b
  rw [Line.rename_num]
  have E := (A.map i).facts.data.basis.env
  have c : AddAdvance.Agree Δ (fun _ : Fin 1 => 0) (fun _ => k.succ) 29 :=
    fun _ => ⟨pad a (by decide), E.symm a⟩
  have h := literalSizeAll (0 : Fin 1) j
  have u := AddAdvance.congrFull E (numeralF 0 j) (by omega) _ _ c (by decide)
  rw [Line.rename_num,Line.rename_num] at u
  exact pad (ap u b) (by omega)

theorem labelFromTag (A : Base Γ) (hj : j ≤ 31) (t : Strong.Pf Γ (Native.tag k j) 0) :
    Strong.Pf Γ (label k j) (2^220) := by
  let P := Native.tag k j
  let Q := numeralF k j
  let R := number k
  let i := Force.addContext Γ P
  let a := Force.addContext (P :: Γ) Q
  let b := Force.addContext (Q :: P :: Γ) R
  have L := literalFromTag (k:=k) (A.map i) hj (get List.mem_cons_self)
  have B := (A.map i).map a
  have N := Probe.literalNumber (x:=k) B.facts hj (get List.mem_cons_self)
  have z := writeLabel (x:=k) (B.map b) hj (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have u := (z.inlineProof N).inlineProof L
  have r := u.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact Strong.pad (r.inlineProof t) (by omega)

/-- A register remains readable at any stage at which it denotes the
same bound variable, including under pushes of unrelated registers. -/
theorem tagView {u : Stage B m} {f : Fin m → Fin n}
    (a : Variable B N) (reg : u.reg 7 = .bvar a) (val : f (u.slots.bound a) = k)
    (A : Base Γ) (hj : j ≤ 31) (t : Strong.Pf Γ (Native.tag k j) 0) :
    Strong.Pf Γ (u.view f (tag j)) (2^220) := by
  rw [Stage.view,tag,labelAt _ a _ _ _ _ reg,labelMap,val]
  exact labelFromTag A hj t

def Reads (u : Stage B m) (f : Fin m → Fin n) (k : Fin n) :=
  ∃ a : Variable B N, u.reg 7 = .bvar a ∧ f (u.slots.bound a) = k

theorem Reads.push {u : Stage B m} {f : Fin m → Fin n} (t : Reads u f k)
    (x : Fin n) (r : Nat) (h : 7 ≠ r) : Reads (u.push r) (Fin.cases x f) k := by
  obtain ⟨a,reg,val⟩ := t
  refine ⟨.there a,?_,val⟩
  change MatrixEval.Limited.assign u.reg r 7 = _
  rw [MatrixEval.Limited.assign,if_neg h,reg]
  rfl

theorem Reads.view {u : Stage B m} {f : Fin m → Fin n} (t : Reads u f k)
    (A : Base Γ) (hj : j ≤ 31) (g : Strong.Pf Γ (Native.tag k j) 0) :
    Strong.Pf Γ (u.view f (tag j)) (2^220) := by
  obtain ⟨a,reg,val⟩ := t
  exact tagView a reg val A hj g

theorem atTag (v k h i M D l L Z X : Fin n) :
    Reads loaded (Probe.pack v k h i M D l L Z X) k :=
  ⟨.there .here,rfl,rfl⟩

theorem tagBefore (A : Base Γ) (hj : j ≤ 31) (t : Strong.Pf Γ (Native.tag k j) 0) :
    Strong.Pf Γ (Probe.bad (tag j) L Z X l D M i h k v) (2^220) :=
  (atTag v k h i M D l L Z X).view A hj t

theorem tagAfter (A : Base Γ) (hj : j ≤ 31) (t : Strong.Pf Γ (Native.tag k j) 0) :
    Strong.Pf Γ (after (tag j) L Z X l D M i h k v x y) (2^220) := by
  have r := ((atTag v k h i M D l L Z X).push x 9 (by decide)).push y 10 (by decide)
  exact r.view A hj t

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail.Loaded
end

