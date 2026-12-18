import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialBuild
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacAccept
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacSteps

/-! # Two separations for the exceptional rows

The first set J lists the ordinary semantic comparisons. The second
keeps exactly those members of J passing the address test. Only this
second set H is sent to the product constructor.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit get extra carry)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Recognize (site)
open Propositional (law)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {U D x y t z a b c σ : Fin n}
    {ps : List (HF.Formula 5)} {f : Fin 17 → Fin n} {g : Fin n → Fin m}

open Special.Alignment (row rowMap rowSize changeRow)
open MP.Tag (cancel mapPair mapLit conflict)
open MP.Tag.Shell (injective)
open Strong (ap)
variable {T e p i j l r M H J w h v s u B : Fin n}

open DecoderArithmetic.Values (closedMap)
open MP.Witness.Reach.Pure (Mod Div)
open Logic.Finite (Stage Bit)
open Strong (room)
open GraphKit (depth_rename)
open Source.Forcing.Decoder (four four_map)
open Special.Alignment (Address member memberSize code codeSize)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {form : Bool} {q : HF.Formula n}

open private Special.Alignment.select from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialCompressed

def Filtered (Γ : List (HF.Formula n)) (U T D e p c l M v : Fin n) : Prop :=
  ∃ J H, Pf Γ (Strong.law (code false) l J (four U T D e)) 0 ∧
       Pf Γ (Strong.law acceptCode J H (four e p c e)) 0 ∧
       AddSeed.Pf Γ (Stage l M H l v) 0

theorem Filtered.map (data : Filtered Γ U T D e p c l M v) (i : Force.extend g Γ Δ) :
    Filtered Δ (g U) (g T) (g D) (g e) (g p) (g c) (g l) (g M) (g v) := by
  obtain ⟨J,H,f,t,s⟩ := data
  have a := carry i f
  have b := carry i t
  have z := DecoderArithmetic.Values.carry i s
  rw [Strong.renameLaw,four_map] at a b
  rw [Stage.map] at z
  exact ⟨g J,g H,a,b,z⟩

private theorem select (law : Pf Γ (Strong.law acceptCode J H (four e p c e)) 0)
    (i : Fin n) :
    Pf Γ ((HF.Formula.mem i H).imp (andF (.mem i J) (accept i e p c))) 26 ∧
    Pf Γ ((andF (.mem i J) (accept i e p c)).imp (.mem i H)) 26 := by
  let σ := four e p c e
  have small := acceptCodeSize.trans (show 184 ≤ 1000 by decide)
  have b := Strong.rowSize small J.succ H.succ (Fin.succ ∘ σ) 0
  have t := (law.allE i).enlarge (max_le le_rfl (fit (by
    change depth (.all (Strong.row acceptCode J.succ H.succ (Fin.succ ∘ σ) 0)) ≤ 4000
    rw [depth]; omega))) le_rfl
  rw [Strong.renameRow] at t
  have r := fit ((Strong.rowSize small J H σ i).trans (by decide))
  have a : Pf Γ (Strong.row acceptCode J H σ i) 2 := t
  have z := And.intro (a.left r) (a.right r)
  simp only [Strong.part,σ,testAccept] at z
  exact z

private theorem acceptFit (i J e p c : Fin n) :
    price (andF (.mem i J) (accept i e p c)) ≤ Strong.K := by
  apply fit
  have := acceptSize i e p c
  rw [depth_and,depth]
  omega

private theorem memberFit (i l U T D e : Fin n) :
    price (andF (.mem i l) (member false i U T D e)) ≤ Strong.K := by
  apply fit
  have := memberSize false i U T D e
  rw [depth_and,depth]
  omega

private theorem openBoth (data : Filtered Γ U T D e p c l M v)
    (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (Div B v) d) :
    Pf Γ (member false i U T D e) (max d 1024+100) ∧
    Pf Γ (accept i e p c) (max d 1024+100) := by
  obtain ⟨J,H,t,k,g⟩ := data
  have b' : Pf Γ (Bit B H i l v) 1000 :=
    (Finite.Stage.hit g m il).enlarge (by decide) le_rfl
  have x := ap (b'.left (fit ((Bit.size ..).trans (by decide)))) src
  have y := ap (select k i).1 (x.right (of_decide_eq_true rfl))
  have z := ap (Special.Alignment.select t i).1 (y.left (acceptFit ..))
  exact ⟨pad (z.right (memberFit ..)) (by omega),pad (y.right (acceptFit ..)) (by omega)⟩

theorem Filtered.read (data : Filtered Γ U T D e p c l M v)
    (addr : Address Γ (if form then 1 else 0) i z a b h r w)
    (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (Div B v) d) :
    Pf Γ (row false form U T D e z a b) (max d 1024+300) :=
  addr.toRow (openBoth data m il src).1

theorem Filtered.valid (data : Filtered Γ U T D e p c l M v)
    (addr : Address Γ 1 i z a b h r w)
    (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (Div B v) d) :
    Pf Γ (deleted z a b e p c) (max d 1024+300) :=
  toDeleted addr (openBoth data m il src).2

private theorem writeBoth (data : Filtered Γ U T D e p c l M v)
    (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (member false i U T D e) d) (keep : Pf Γ (accept i e p c) d) :
    Pf Γ (Div B v) (max d 1024+200) := by
  obtain ⟨J,H,t,k,g⟩ := data
  have y : Pf Γ (.mem i l) 0 := il.enlarge (by decide) le_rfl
  have u := ap (Special.Alignment.select t i).2 (y.andI src (memberFit ..))
  have z := ap (select k i).2 (u.andI keep (acceptFit ..))
  have b' : Pf Γ (Bit B H i l v) 1000 :=
    (Finite.Stage.hit g m il).enlarge (by decide) le_rfl
  exact pad (ap (b'.right (fit ((Bit.size ..).trans (by decide))))
    (y.andI z (of_decide_eq_true rfl))) (by omega)

theorem Filtered.writeForm (data : Filtered Γ U T D e p c l M v)
    (addr : Address Γ 1 i z a b h r w)
    (C : MP.Context Γ U) (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (row false true U T D e z a b) d) (ok : Pf Γ (deleted z a b e p c) d) :
    Pf Γ (Div B v) (max d (2^225)+3500) := by
  have u := addr.memberOf (form:=true) C src
  exact pad (writeBoth data m il u (pad (acceptForm addr C ok) (by omega))) (by omega)

theorem Filtered.writeTerm (data : Filtered Γ U T D e p c l M v)
    (addr : Address Γ 0 i z a b h r w)
    (C : MP.Context Γ U) (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (row false false U T D e z a b) d) :
    Pf Γ (Div B v) (max d (2^225)+3500) := by
  have u := addr.memberOf (form:=false) C src
  exact pad (writeBoth data m il u (pad (acceptTerm addr C e p c) (by omega))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Vac
end
