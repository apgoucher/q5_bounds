import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflLaw
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermInduct

/-! # The substitution theorem at membership and equality

Universal agreement of the two outputs, together with existence on
both sides, yields transport of each actual output in either direction.
The atomic comparison then applies to the two term positions separately.
-/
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

open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Unary.Alignment (equalAt)
variable {ρ : Fin 6 → Fin n} {op : Nat} {i' j' : Fin n}

theorem reverseSame (A : Base Γ) (h : Pf Γ (same T s t a b) d) :
    Pf Γ (same T t s b a) (d+32) := by
  refine sameIntro (d:=d+20) ?_
  intro m Δ g e u v l r
  have p := carry e h
  rw [sameMap] at p
  exact pad (Order.AtRank.symm (by decide) (A.map e).eq (sameUse p r l)) (by omega)

private theorem moveValue (A : Base Γ) (k : Pf Γ (.eq v u) d) (h : Pf Γ (tripleF T b t v) 0) :
    Pf Γ (tripleF T b t u) (d+512) := by
  have w (i : Fin n) : Pf Γ (.eq i i) (d+5) :=
    pad (Order.AtRank.refl (by decide) A.eq i) (by omega)
  have f : Order.AtRank.Agree Strong.K Γ (Decoder.four T b t v) (Decoder.four T b t u) (d+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact ⟨w T,w T⟩
    · exact ⟨w b,w b⟩
    · exact ⟨w t,w t⟩
    · exact ⟨pad k (by omega),Order.AtRank.symm (by decide) A.eq k⟩
  have l := Order.AtRank.congr A.eq (tripleF 0 1 2 3) (of_decide_eq_true rfl) _ _ f (by omega)
  rw [tripleMap,tripleMap,GuardRewrite.Lookup.tripleDepth] at l
  exact pad (ap l h) (by omega)

theorem transferValue (A : Base Γ) (h : Pf Γ (same T s t a b) d)
    (v : Pf Γ (Term.total T b t) e) (src : Pf Γ (tripleF T a s u) 0) :
    Pf Γ (tripleF T b t u) (max d e+600) := by
  let P := tripleF T.succ b.succ t.succ 0
  let H := P :: Γ.map (rename Fin.succ)
  have r : Pf H P 0 := get List.mem_cons_self
  have ext := Strong.bind Γ P
  have q := carry ext h
  rw [sameMap] at q
  have l := Strong.raise P src
  rw [tripleMap] at l
  have z := Order.AtRank.symm (by decide) (A.map ext).eq (sameUse q l r)
  have out := moveValue (A.map ext) z r
  have w : Pf H (rename Fin.succ (tripleF T b t u)) (max d (max 0 0)+10+5+512) := by
    rw [tripleMap]; exact out
  exact pad (v.exE (q:=tripleF T b t u) (p:=P) w
    (by rw [price,depth_ex]; unfold P; rw [GuardRewrite.Lookup.tripleDepth];decide)
    (by rw [price,GuardRewrite.Lookup.tripleDepth]; decide)) (by omega)

private theorem projectSame (A : Base Γ) (h : Pf Γ (same T s t a b) d)
    (v : Pf Γ (Term.total T b t) e) :
    Pf Γ (equalAt T s t a b) (max d e+606) := by
  let P := tripleF T.succ a.succ s.succ 0
  have ext := Strong.bind Γ P
  have q := carry ext h
  have r := carry ext v
  rw [sameMap] at q
  rw [Term.totalMap] at r
  have out := transferValue (A.map ext) q r (u:=0) (get List.mem_cons_self)
  apply out.impI.allI.enlarge _ le_rfl
  simp only [P,price,depth,Strong.K,GuardRewrite.Lookup.tripleDepth]
  decide

theorem convert (A : Base Γ) (G : Ground Γ U) (paid : Order.closed n Term.law ∈ Γ)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (ls : Pf Γ (.mem s U) 8192) (lt : Pf Γ (.mem t U) 8192)
    (na : Pf Γ (number a) 512) (nb : Pf Γ (number b) 512) (h : Pf Γ (same T s t a b) d) :
    Pf Γ (equalAt T s t a b) (max d (2^232)+4096) ∧
    Pf Γ (equalAt T t s b a) (max d (2^232)+4096) :=
  ⟨pad (projectSame A h (Term.totality A G paid terms lt nb)) (by omega),
    pad (projectSame A (reverseSame A h) (Term.totality A G paid terms ls na)) (by omega)⟩

theorem stepAtom (A : Base Γ) (G : Ground Γ (ρ 2)) (B : Children.Frame Γ ρ)
    (paid : Order.closed n Term.law ∈ Γ)
    (terms : Pf Γ (rename (two (ρ 2) (ρ 4)) Line.termsF) 8192)
    (hk : op = 2 ∨ op = 3) (left : Atomic Γ op a i j) (right : Atomic Γ op b i' j')
    (first : Pf Γ (row insert false (ρ 2) (ρ 4) (ρ 3) x z i i') d)
    (second : Pf Γ (row insert false (ρ 2) (ρ 4) (ρ 3) x z j j') d) :
    Pf Γ (row insert true (ρ 2) (ρ 4) (ρ 3) x z a b) (max d (2^232)+13500) := by
  refine rowIntro (d:=max d (2^232)+13490) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := unpack u
  have p := carry e first
  have q := carry e second
  rw [rowMap] at p q
  have P := DecoderArithmetic.Values.closedMap e paid
  have tm := carry e terms
  rw [Line.rename_comp,SetArithmetic.two_map] at tm
  have L := left.map e
  have R := right.map e
  have ls := pad l (show 24 ≤ 8192 by decide)
  have lt := pad r (show 48 ≤ 8192 by decide)
  obtain ⟨v,w⟩ := convert (A.map e) (G.map e) P tm ls lt L.left R.left (rowUse p u)
  obtain ⟨v',w'⟩ := convert (A.map e) (G.map e) P tm ls lt L.right R.right (rowUse q u)
  exact pad (Atomic.compare (A.map e) (G.map e) (B.map e)
    ls lt hk L R v w v' w') (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
