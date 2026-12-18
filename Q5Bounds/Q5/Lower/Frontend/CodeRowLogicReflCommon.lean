import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflShape

/-! # A true equality yields one value for both operands

The diagram names its own two terms and its own two values. Inverting
the tag identifies the term indices. Its equality conjunct identifies
the values, so both rows can be transported to a single value. No
functionality assumption on the term table is required.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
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
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
  from Q5Bounds.Q5.Lower.Frontend.SatisfactionAtoms

def common (T x y σ : Fin n) := ex (andF (tripleF T.succ x.succ σ.succ 0)
  (tripleF T.succ y.succ σ.succ 0))

theorem commonDepth (T x y σ : Fin n) : depth (common T x y σ) ≤ 100 := of_decide_eq_true rfl

theorem commonMap (g : Fin n → Fin m) (T x y σ : Fin n) :
    rename g (common T x y σ) = common (g T) (g x) (g y) (g σ) := rfl

theorem moveRow (E : Order.EqEnv Γ) (l : Pf Γ (.eq i x) (2^226+200))
    (r : Pf Γ (.eq u v) (2^226+200)) (h : Pf Γ (tripleF T i σ u) 144) :
    Pf Γ (tripleF T x σ v) (2^227) := by
  have idt (w : Fin n) : Pf Γ (.eq w w) (2^226+200+5) :=
    pad (Order.AtRank.refl (by decide) E w) (by decide)
  have a : Order.AtRank.Agree Strong.K Γ (Decoder.four T i σ u) (Decoder.four T x σ v)
      (2^226+200+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨idt T,idt T⟩
    · exact ⟨pad l (by decide),Order.AtRank.symm (by decide) E l⟩
    · exact ⟨idt σ,idt σ⟩
    · exact ⟨pad r (by decide),Order.AtRank.symm (by decide) E r⟩
  have z := Order.AtRank.congr E (tripleF 0 1 2 3)
    (of_decide_eq_true rfl) _ _ a (by decide)
  change Pf Γ ((tripleF T i σ u).imp (tripleF T x σ v)) (2^226+200+5+64+12*30) at z
  exact pad (ap z h) (by decide)

private theorem dropFirst (h : Move Γ p .bot d) : Move Γ (andF p q) .bot (max d 24+3) := by
  intro sp sq
  let F := andF p q
  have r : Pf (F :: Γ) F 0 := get List.mem_cons_self
  obtain ⟨z,_,s,_⟩ := MP.parts r sp
  exact pad (Recognize.close sp sq (ap (extra F (h s sq)) z)) (by omega)

private def branches (a i j u v : Fin n) :=
  orF (andF (Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt a i j) (.mem u v))
    (andF (MP.Tag.binary 3 a i j) (.eq u v))

private theorem compare (A : Shape Γ U a x y)
    (h : Pf Γ (branches a i j u v) 96)
    (small : depth (branches a i j u v) ≤ 2000) :
    Pf Γ (.eq i x) (2^226+200) ∧ Pf Γ (.eq j y) (2^226+200) ∧ Pf Γ (.eq u v) (2^226+200) := by
  unfold branches at h small
  rw [DecoderLookup.orDepth] at small
  have notMem := dropFirst (q:=HF.Formula.mem u v)
    (rejectMembership (i:=i) (j:=j) A.label) (by omega) (of_decide_eq_true rfl)
  have right := ap h notMem
  have sm : depth (andF (MP.Tag.binary 3 a i j) (.eq u v)) ≤ 2000 := by omega
  obtain ⟨read,eq,_⟩ := MP.parts right sm
  let P := MP.Tag.binary 3 a i j
  obtain ⟨l,r⟩ := (A.map (Force.addContext Γ P)).identify (i:=i) (j:=j)
    (get (d:=0) List.mem_cons_self) (by decide)
  exact ⟨pad (l.inlineProof read) (by decide),pad (r.inlineProof read) (by decide),
    pad eq (by decide)⟩

private def row (T σ a i j u v : Fin n) :=
  andF (number i) (andF (number j) (andF (tripleF T i σ u)
    (andF (tripleF T j σ v) (branches a i j u v))))

private theorem capture (A : Shape Γ U a x y) :
    Move Γ (row T σ a i j u v) (common T x y σ) (2^227+38) := by
  intro s t
  let P := row T σ a i j u v
  have h : Pf (P :: Γ) P 0 := get List.mem_cons_self
  obtain ⟨_,w,_,r⟩ := MP.parts h s
  obtain ⟨_,b,_,s'⟩ := MP.parts w r
  obtain ⟨l,c,_,w'⟩ := MP.parts b s'
  obtain ⟨right,br,_,sb⟩ := MP.parts c w'
  have C := A.map (Force.addContext _ P)
  obtain ⟨lx,ry,eq⟩ := compare C br sb
  have E := C.ctx.env
  have left := moveRow E lx eq (pad l (by decide))
  have rr := moveRow E ry (pad (Order.AtRank.refl (by decide) E v) (by decide)) (pad right (by decide))
  have out : Build (P :: Γ) (common T x y σ) Strong.K (2^227+36) := by
    apply Build.one v
    rw [Line.rename_and]
    exact (done left).and (done rr)
  exact Recognize.close s t (out (fit (by omega)))

open private Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

private theorem rowMap (g : Fin n → Fin m) :
    rename g (row T σ a i j u v) = row (g T) (g σ) (g a) (g i) (g j) (g u) (g v) := by
  simp only [row,branches,Line.rename_and,Line.rename_number,Line.rename_or,rename,
    Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt,
    Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt,
    MP.Tag.binary,Source.Forcing.Arithmetic.Test.tagged,Line.rename_ex,Line.rename_num,
    Line.rename_pair]
  rfl

theorem Shape.opened (A : Shape Γ U a x y) :
    Move Γ (rename (three σ a T) Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms)
      (common T x y σ) (2^227+38+54+54+54+54) := by
  change Move Γ (rename (three σ a T) (ex (ex (ex (ex (row 6 4 5 3 2 1 0)))))) _ _
  simp only [Line.rename_ex,rowMap]
  refine Move.eliminate (Move.eliminate (Move.eliminate (Move.eliminate ?_)))
  simp only [commonMap]
  exact capture (T:=T.succ.succ.succ.succ) (σ:=σ.succ.succ.succ.succ)
    (i:=3) (j:=2) (u:=1) (v:=0) A.fresh.fresh.fresh.fresh

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
end
