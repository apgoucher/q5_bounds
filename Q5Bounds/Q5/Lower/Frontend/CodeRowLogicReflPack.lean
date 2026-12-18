import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflMeaning

/-! # Constructing a diagram entry from a valuation of its two terms -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
  from Q5Bounds.Q5.Lower.Frontend.SatisfactionAtoms
local notation "memAt" => Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
local notation "atomTest" => Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
open private Equal.branches Equal.row Equal.rowMap Equal.compare
  from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflCommon
variable {op : Nat} {h w i' j' : Fin n}

theorem Atomic.memTag (H : Atomic Γ 2 a i j) : Pf Γ (memAt a i j) 144 := by
  obtain ⟨h,r,p,tag,out,idx,t⟩ := H.code
  rw [if_pos rfl] at t
  obtain ⟨o,e,tail⟩ := t
  have w : Build Γ (MP.Tag.binary 2 a i p) Strong.K 72 := by
    apply Build.one (d:=60) r
    rw [Line.rename_and,Line.rename_pair,tagged,Line.rename_ex,
      Line.rename_and,Line.rename_num,Line.rename_pair]
    exact (done idx).and (done (Gate.taggedAt (by decide) tag out))
  have sm := MP.Tag.tagSize (k:=2) (by decide) a.succ 0
  have v : Pf Γ (MP.Tag.binary 2 a i p) 72 :=
    w (fit (by rw [MP.Tag.binary,depth_ex,depth_and,MP.Tag.size]; omega))
  have c : Build Γ (memAt a i j) Strong.K 144 := by
    apply Build.two (d:=120) o p
    rw [Line.rename_and,Line.rename_num,Line.rename_and,Line.rename_pair,
      Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt,Line.rename_ex,
      Line.rename_and,Line.rename_pair,tagged,Line.rename_ex,Line.rename_and,
      Line.rename_num,Line.rename_pair]
    exact (done e).and ((done tail).and (done v))
  apply c
  apply fit
  have o := MP.Tag.tagSize (k:=2) (by decide) a.succ.succ.succ 0
  have z := literalSizeAll (1 : Fin (n+2)) 0
  simp only [Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt,
    Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt,depth_ex,depth_and,MP.Tag.size]
  omega

theorem Atomic.construct (H : Atomic Γ op a i j)
    (hk : op = 2 ∨ op = 3) (ok : Pf Γ (rel op u v) 48) :
    Trail.Fits Γ (Equal.branches a i j u v) 224 := by
  unfold Equal.branches
  rcases hk with rfl|rfl
  · exact ((Trail.done H.memTag).and (Trail.done (a:=.mem u v) ok) |>.left _).pad (by decide)
  · obtain ⟨h,r,p,tag,out,inn,e⟩ := H.code
    have e' : p = j := e
    subst p
    exact ((Trail.done (Gate.eqBinary tag out inn)).and
      (Trail.done (a:=.eq u v) ok) |>.right _).pad (by decide)

def tuple (op : Nat) (T s i j u v : Fin n) :=
  andF (tripleF T i s u) (andF (tripleF T j s v) (rel op u v))

theorem Atomic.packed (H : Atomic Γ op a i j) (hk : op = 2 ∨ op = 3) :
    Move Γ (tuple op T s i j u v) (rename (three s a T) atomTest) 700 := by
  intro l r
  let P := tuple op T s i j u v
  have e := Force.addContext Γ P
  have h : Pf (P::Γ) P 0 := get List.mem_cons_self
  obtain ⟨lu,z,_,sm⟩ := MP.parts h l
  obtain ⟨rv,test,_⟩ := MP.parts z sm
  have t : Trail.Fits (P::Γ) (Equal.row T s a i j u v) (512+48) :=
    (Trail.done (extra P H.left)).and ((Trail.done (extra P H.right)).and
      ((Trail.done lu).and ((Trail.done rv).and ((H.map e).construct hk test))))
  have p : Build (P::Γ) (rename (three s a T) atomTest) Strong.K (512+48+48) := by
    change Build _ (rename (three s a T) (ex (ex (ex (ex (Equal.row 6 4 5 3 2 1 0)))))) _ _
    simp only [Line.rename_ex,Equal.rowMap]
    apply Build.two i j
    rw [Line.rename_ex,Line.rename_ex,Equal.rowMap]
    apply Build.two u v
    rw [Equal.rowMap]
    intro _
    apply t
    have w : depth (rename (Fin.cases v (Fin.cases u (Fin.cases j (Fin.cases i (three s a T)))))
        (Equal.row 6 4 5 3 2 1 0)) ≤ 2^245 := by
      rw [depth_rename] at r ⊢
      change depth (ex (ex (ex (ex (Equal.row 6 4 5 3 2 1 0))))) ≤ 2000 at r
      simp only [depth_ex] at r
      omega
    rw [Equal.rowMap] at w
    exact w
  exact pad (Recognize.close l r (p (fit (by omega)))) (by decide)

theorem Atomic.enter (H : Atomic Γ op a i j) (hk : op = 2 ∨ op = 3) :
    Move Γ (meaning op T s i j) (rename (three s a T) atomTest) (700+54+54) := by
  refine Move.eliminate (Move.eliminate ?_)
  have fresh {m} (B : List (HF.Formula m)) :
      Force.extend Fin.succ B (B.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have e := Force.comp (fresh Γ) (fresh _)
  rw [Line.rename_comp,Line.rename_comp,SetArithmetic.three_map]
  exact Atomic.packed (T:=T.succ.succ) (s:=s.succ.succ) (u:=1) (v:=0) (H.map e) hk

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
