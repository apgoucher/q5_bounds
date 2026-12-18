import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflAtomic

/-! # Recovering term outputs and their comparison from the atomic diagram -/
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

def rel (op : Nat) (u v : Fin n) : HF.Formula n := if op = 2 then .mem u v else .eq u v

theorem relSize (op : Nat) (u v : Fin n) : depth (rel op u v) = 0 := by
  unfold rel
  split <;> rfl

theorem relMap (g : Fin n → Fin m) (op : Nat) :
    rename g (rel op u v) = rel op (g u) (g v) := by
  unfold rel
  split <;> rfl

def meaning (op : Nat) (T s i j : Fin n) :=
  ex (ex (andF (tripleF T.succ.succ i.succ.succ s.succ.succ 1)
    (andF (tripleF T.succ.succ j.succ.succ s.succ.succ 0) (rel op 1 0))))

theorem meaningSize (op : Nat) (T s i j : Fin n) : depth (meaning op T s i j) ≤ 100 := by
  simp only [meaning,depth_ex,depth_and,GuardRewrite.Lookup.tripleDepth,relSize]
  decide

theorem meaningMap (g : Fin n → Fin m) (op : Nat) :
    rename g (meaning op T s i j) = meaning op (g T) (g s) (g i) (g j) := by
  simp only [meaning,Line.rename_ex,Line.rename_and,tripleMap,relMap]
  rfl

theorem Atomic.recognize (A : Atomic Γ op a i j) (C : MP.Context Γ U)
    (hk : op = 2 ∨ op = 3)
    (h : Pf Γ (Equal.branches a x y u v) 96)
    (small : depth (Equal.branches a x y u v) ≤ 2000) :
    Pf Γ (.eq x i) (2^226+200) ∧ Pf Γ (.eq y j) (2^226+200) ∧
    Pf Γ (rel op u v) (2^226+200) := by
  rcases hk with rfl|rfl
  · unfold Equal.branches at h small
    rw [DecoderLookup.orDepth] at small
    let P := andF (memAt a x y) (.mem u v)
    let Q := andF (MP.Tag.binary 3 a x y) (.eq u v)
    have sm : depth P ≤ 2000 := by unfold P;omega
    have bad : Pf (Q::Γ) .bot (2^225) := by
      obtain ⟨f,_⟩ := MP.parts (get (p:=Q) (d:=0) (Γ:=Q::Γ) List.mem_cons_self) (by omega)
      rw [← MP.Tag.binaryEq a] at f
      have L := (A.label C (by decide)).map (Force.addContext Γ Q)
      exact L.binary (D:=a) (x:=x) (y:=y) 3 (by decide) (by decide) (pad f (by decide))
    have nq := Recognize.close (by unfold Q;omega) (of_decide_eq_true rfl) bad
    have left : Pf Γ P (2^225+40) := by
      have r := ap (extra (P.imp .bot) h) (get (p:=P.imp .bot) (d:=0) List.mem_cons_self)
      apply (ap (extra _ nq) r).impI.classical.enlarge _ (by decide)
      simp only [price,Strong.K,depth];omega
    obtain ⟨read,mem,s,_⟩ := MP.parts left sm
    have fields := ap (A.memIdentify C s (of_decide_eq_true rfl)) read
    exact ⟨pad (fields.left (of_decide_eq_true rfl)) (by decide),
      pad (fields.right (of_decide_eq_true rfl)) (by decide),pad mem (by decide)⟩
  · exact Equal.compare (A.shape C) h small

private theorem Atomic.capture (A : Atomic Γ op a i j) (C : MP.Context Γ U)
    (hk : op = 2 ∨ op = 3) :
    Move Γ (Equal.row T s a x y u v) (meaning op T s i j) (2^227+74) := by
  intro l r
  let P := Equal.row T s a x y u v
  have h : Pf (P :: Γ) P 0 := get List.mem_cons_self
  obtain ⟨_,w,_,r'⟩ := MP.parts h l
  obtain ⟨_,b,_,s'⟩ := MP.parts w r'
  obtain ⟨tr,c,_,w'⟩ := MP.parts b s'
  obtain ⟨right,br,_,sb⟩ := MP.parts c w'
  have e := Force.addContext Γ P
  have E := (C.map e).env
  obtain ⟨lx,ry,test⟩ := (A.map e).recognize (C.map e) hk br sb
  have left := Equal.moveRow E lx (pad (Order.AtRank.refl (by decide) E u) (by decide))
    (pad tr (by decide))
  have rr := Equal.moveRow E ry (pad (Order.AtRank.refl (by decide) E v) (by decide))
    (pad right (by decide))
  have out : Build (P :: Γ) (meaning op T s i j) Strong.K (2^227+72) := by
    unfold meaning
    apply Build.two u v
    rw [Line.rename_and,tripleMap,Line.rename_and,tripleMap,relMap]
    exact (done left).and ((done rr).and (done test))
  exact Recognize.close l r (out (fit (by omega)))

theorem Atomic.unfolded (A : Atomic Γ op a i j) (C : MP.Context Γ U)
    (hk : op = 2 ∨ op = 3) :
    Move Γ (rename (three s a T) atomTest)
      (meaning op T s i j) (2^227+74+54+54+54+54) := by
  change Move Γ (rename (three s a T) (ex (ex (ex (ex (Equal.row 6 4 5 3 2 1 0)))))) _ _
  simp only [Line.rename_ex,Equal.rowMap]
  refine Move.eliminate (Move.eliminate (Move.eliminate (Move.eliminate ?_)))
  simp only [meaningMap]
  have fresh {m} (H : List (HF.Formula m)) :
      Force.extend Fin.succ H (H.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
  have e := Force.comp (fresh Γ) (Force.comp (fresh _) (Force.comp (fresh _) (fresh _)))
  exact Atomic.capture (T:=T.succ.succ.succ.succ) (s:=s.succ.succ.succ.succ)
    (x:=3) (y:=2) (u:=1) (v:=0) (A.map e) (C.map e) hk

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
