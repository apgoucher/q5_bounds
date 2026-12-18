import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleAll
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstMember

/-! # Arithmetic read and write operations for free-substitution rows -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div divSizeSmall)
open Rejection.Probe.Logic.Finite (Stage Bit)
open Rejection.Probe.Logic.Special.Alignment (Address)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get ap extra carry fit room)
open HistoryAgreement.Graph (Ground)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}
variable {U H N c h L P W : Fin n} {op : Nat}
open Source.Forcing.Arithmetic.Test (pairF)
open private Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.rename_prod from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

/-- The set of addresses is retained in the proof of the correspondence.
Only the length, modulus multiplier and product occur in the arithmetic code. -/
def Compressed (Γ : List (HF.Formula n)) (U T D N W l M v : Fin n) : Prop :=
  ∃ P H, AddSeed.Pf Γ (pairF N W P) 0 ∧
       Pf Γ (Strong.law code l H (Source.Forcing.Decoder.four U T D P)) 0 ∧
       AddSeed.Pf Γ (Stage l M H l v) 0

theorem Compressed.map (c : Compressed Γ U T D N W l M v) (e : Force.extend f Γ Δ) :
    Compressed Δ (f U) (f T) (f D) (f N) (f W) (f l) (f M) (f v) := by
  obtain ⟨P,H,pr,t,b⟩ := c
  have p := carry e t
  have q := Values.carry e b
  rw [Strong.renameLaw,Source.Forcing.Decoder.four_map] at p
  rw [Stage.map] at q
  have r := Values.carry e pr
  rw [Line.rename_pair] at r
  exact ⟨f P,f H,r,p,q⟩

private theorem rowOf (law : Pf Γ (Strong.law code l H (Source.Forcing.Decoder.four U T D x)) 0)
    (i : Fin n) :
    Pf Γ ((HF.Formula.mem i H).imp (andF (.mem i l) (member i U T D x))) 26 ∧
    Pf Γ ((andF (.mem i l) (member i U T D x)).imp (.mem i H)) 26 := by
  let σ := Source.Forcing.Decoder.four U T D x
  have small := codeSize.trans (show 210 ≤ 1000 by decide)
  have b := Strong.rowSize small l.succ H.succ (Fin.succ ∘ σ) 0
  have t := (law.allE i).enlarge (max_le le_rfl (fit (by
    change depth (.all (Strong.row code l.succ H.succ (Fin.succ ∘ σ) 0)) ≤ 4000
    rw [depth]; omega))) le_rfl
  rw [Strong.renameRow] at t
  have r := fit ((Strong.rowSize small l H σ i).trans (by decide))
  have a : Pf Γ (Strong.row code l H σ i) 2 := t
  have z := And.intro (a.left r) (a.right r)
  simp only [Strong.part,σ,testCode] at z
  exact z

theorem Compressed.read (c : Compressed Γ U T D N W l M v)
    (hj : op ≤ 4) (q : Address Γ op i z a b h r w)
    (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (Div B v) d) : Pf Γ (field op U T D N W z a b) (max d 1024+500) := by
  obtain ⟨P,H,pr,t,g⟩ := c
  have b := Stage.hit g m il
  have b' : Pf Γ (Bit B H i l v) 1000 := b.enlarge (by decide) le_rfl
  have p := ap (b'.left (fit ((Bit.size ..).trans (by decide)))) src
  have u := ap (rowOf t i).1 (p.right (of_decide_eq_true rfl))
  have s : depth (andF (.mem i l) (member i U T D P)) ≤ 4000 := by
    have := memberSize i U T D P
    rw [depth_and,depth]
    omega
  exact pad (toRow hj q (pr.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl) (u.right (fit s))) (by omega)

theorem Compressed.write (c : Compressed Γ U T D N W l M v)
    (hj : op ≤ 4) (q : Address Γ op i z a b h r w)
    (C : MP.Context Γ U) (m : Mod Γ M i s u B) (il : AddSeed.Pf Γ (.mem i l) 0)
    (src : Pf Γ (field op U T D N W z a b) d) :
    Pf Γ (Div B v) (max d (2^225)+3600) := by
  obtain ⟨P,H,pr,t,g⟩ := c
  have entry := memberOf q C hj (pr.enlarge (show AddSeed.K ≤ Strong.K by decide)
    (show 0 ≤ 48 by decide)) src
  have y : Pf Γ (.mem i l) 0 := il.enlarge (by decide) le_rfl
  have s : depth (andF (.mem i l) (member i U T D P)) ≤ 4000 := by
    have := memberSize i U T D P
    rw [depth_and,depth]
    omega
  have u := ap (rowOf t i).2 (y.andI entry (fit s))
  have b' : Pf Γ (Bit B H i l v) 1000 :=
    (Stage.hit g m il).enlarge (by decide) le_rfl
  exact pad (ap (b'.right (fit ((Bit.size ..).trans (by decide))))
    (y.andI u (of_decide_eq_true rfl))) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst.Finite
end
