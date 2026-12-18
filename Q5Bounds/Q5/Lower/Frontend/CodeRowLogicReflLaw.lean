import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflPack

/-! # Atomic satisfaction on a pair of assignments -/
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

open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Unary.Alignment (equalAt equalMap equalUse)
open GuardRewrite (Bi)
variable {ρ : Fin 6 → Fin n}

theorem Atomic.lawOf (A : Base Γ) (G : Ground Γ (ρ 2)) (B : Children.Frame Γ ρ)
    (live : Pf Γ (.mem s (ρ 2)) 8192) (hk : op = 2 ∨ op = 3) (H : Atomic Γ op a i j) :
    Pf Γ (law (sat (ρ 2) (ρ 3) a s) (meaning op (ρ 4) s i j)) (2^232+8192) := by
  obtain ⟨_,_,_,tag,out,_⟩ := H.code
  have truth := Gate.atomShort (D:=ρ 3) A G live H.parent hk tag out
  have sm := fit (p:=law (sat (ρ 2) (ρ 3) a s) (entry (ρ 3) a s)) (by
    simp only [law,depth_and,depth,satDepth,DecoderLookup.entryDepth]
    decide)
  have sz : depth (rename (three s a (ρ 4)) atomTest) ≤ 2000 := by
    rw [depth_rename]
    decide +kernel
  have f := Equal.readDiagram B live H.parent
  have b := Quantified.readDiagram B live (pad H.parent (by decide))
  have h := meaningSize op (ρ 4) s i j
  have l := H.unfolded (Gate.baseContext A G) hk sz (h.trans (by decide))
  have r := H.enter hk (h.trans (by decide)) sz
  let P := sat (ρ 2) (ρ 3) a s
  let Q := meaning op (ρ 4) s i j
  have u := ap (extra P l) (ap (extra P f)
    (ap (extra P (truth.left sm)) (get (d:=0) List.mem_cons_self)))
  have v := ap (extra Q (truth.right sm)) (ap (extra Q b)
    (ap (extra Q r) (get (d:=0) List.mem_cons_self)))
  have u' := Recognize.close ((satDepth ..).le.trans (by decide)) (h.trans (by decide)) u
  have v' := Recognize.close (h.trans (by decide)) ((satDepth ..).le.trans (by decide)) v
  exact pad (u'.andI v' (fit (by simp only [depth_and,depth,satDepth];omega))) (by decide)

private theorem forwardAt (l : Pf Γ (equalAt T s t i i') d)
    (r : Pf Γ (equalAt T s t j j') d) :
    Move Γ (tuple op T s i j u v) (meaning op T t i' j') (d+160) := by
  intro f q
  let P := tuple op T s i j u v
  obtain ⟨left,g,_,sm⟩ := MP.parts (get (d:=0) (p:=P) (Γ:=P::Γ) List.mem_cons_self) f
  obtain ⟨right,test,_⟩ := MP.parts g sm
  have w : Build (P::Γ) (meaning op T t i' j') Strong.K
      (max (max d 24+6) (max (max d 48+6) 48+24)+24+24) := by
    apply Build.two u v
    rw [Line.rename_and,tripleMap,Line.rename_and,tripleMap,relMap]
    exact (done (equalUse (extra P l) left)).and
      ((done (equalUse (extra P r) right)).and (done test))
  exact pad (Recognize.close f q (w (fit (by omega)))) (by omega)

theorem transferMeaning (op : Nat) (l : Pf Γ (equalAt T s t i i') d)
    (r : Pf Γ (equalAt T s t j j') d) :
    Pf Γ ((meaning op T s i j).imp (meaning op T t i' j')) (d+268) := by
  have w : Move Γ (meaning op T s i j) (meaning op T t i' j') (d+160+54+54) := by
    refine Move.eliminate (Move.eliminate ?_)
    have fresh {m} (H : List (HF.Formula m)) :
        Force.extend Fin.succ H (H.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h
    have e := Force.comp (fresh Γ) (fresh _)
    have L := carry e l
    have R := carry e r
    rw [equalMap] at L R
    rw [meaningMap,meaningMap]
    exact forwardAt (u:=1) (v:=0) L R
  exact w ((meaningSize ..).trans (by decide)) ((meaningSize ..).trans (by decide))

theorem Atomic.compare (A : Base Γ) (G : Ground Γ (ρ 2)) (B : Children.Frame Γ ρ)
    (ls : Pf Γ (.mem s (ρ 2)) 8192) (lt : Pf Γ (.mem t (ρ 2)) 8192)
    (hk : op = 2 ∨ op = 3) (left : Atomic Γ op a i j) (right : Atomic Γ op b i' j')
    (f : Pf Γ (equalAt (ρ 4) s t i i') d) (f' : Pf Γ (equalAt (ρ 4) t s i' i) d)
    (g : Pf Γ (equalAt (ρ 4) s t j j') d) (g' : Pf Γ (equalAt (ρ 4) t s j' j) d) :
    Pf Γ (law (sat (ρ 2) (ρ 3) a s) (sat (ρ 2) (ρ 3) b t)) (max d (2^232)+9000) := by
  have w := Bi.ofProofs (transferMeaning op f g) (transferMeaning op f' g')
  exact pad (linkage ((meaningSize ..).trans (by decide)) ((meaningSize ..).trans (by decide))
    (left.lawOf A G B ls hk) (right.lawOf A G B lt hk) w) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
