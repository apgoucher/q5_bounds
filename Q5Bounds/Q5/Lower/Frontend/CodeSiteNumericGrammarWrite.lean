import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReadWideEntry
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericWideRow
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofWrite

/-! # Writing any positive entry inside a scanner's radius

Open the given entry just once and use its address throughout.
The three strict inequalities imply the address fits in the sheet.
This order avoids choosing a second representative of the entry.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Probe.Logic.Special
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open DecoderArithmetic.Values (num)
open Root.Proof (entryF entryMap entrySize entered)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)}
    {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {W R l M v c L a b x : Fin n} {α β γ : E} {p q : P}

theorem Sheet.writeEntry320 (sheet : Sheet Γ Root.member (fun _ => W) R l M c v)
    (A : Base Γ) (win : Window Γ L R l M c)
    (lim : t.Limit f L) (rl : Register t f 2 l) (rc : Register t f 3 c) (rm : Register t f 4 M)
    (hk : k ≤ 1) (tx : Tree Γ t.slots f t.reg α x 312)
    (ta : Tree Γ t.slots f t.reg β a 312) (tb : Tree Γ t.slots f t.reg γ b 312)
    (fx : avoids 11 α) (fa : avoids 11 β) (fb : avoids 11 γ)
    (lx : Pf Γ (.mem x R) d) (la : Pf Γ (.mem a R) d) (lb : Pf Γ (.mem b R) d)
    (hit : Pf Γ (entryF k W x a b) e) :
    Fits Γ (t.view f (MatrixEval.Table.row k α β γ)) (max (max e d) (2^231) + 2^229) := by
  intro size
  let P := t.view f (MatrixEval.Table.row k α β γ)
  let N := P.imp .bot
  let H := entryF k W x a b
  let e₁ := Force.addContext Γ H
  let ext := Force.comp e₁ (Force.addContext (H::Γ) N)
  have no : Pf (N::H::Γ) N 0 := get List.mem_cons_self
  have src : Pf (N::H::Γ) H 0 := get (.tail _ List.mem_cons_self)
  let cost := max d (2^231)
  have bad : Pf (N::H::Γ) .bot (cost+10000) := by
    refine pad (Root.Proof.withEntry (Q:=.bot) (d:=cost+6100) hk src
      (of_decide_eq_true rfl) ?_) (by omega)
    intro o Δ g j i h r w ni present addr
    let i₀ := Force.comp ext j
    refine pad (Counter.factorAt (d:=cost+600) (A.map i₀)
      (num i₀ (AddSeed.pad sheet.nm (by decide))) ni ?_) (by omega)
    intro u Θ g' j' s y z md
    let h' := Force.comp i₀ j'
    have cap := (sheet.capacity.map h').bound (A.map h') (addr.map j') (by omega)
      (carry h' lx) (carry h' la) (carry h' lb)
    let I := HF.Formula.mem (g' i) (g' (g l))
    let bump := Force.addContext Θ I
    let whole := Force.comp h' bump
    let F : Fin n → Fin u := g' ∘ g
    have proof := carry (Force.comp j' bump) present
    have here := addr.map (Force.comp j' bump)
    have q := (sheet.map whole).writeRow320 (A.map whole) (lim.map F)
      (rl.map F) (rc.map F) (rm.map F) (AddSeed.pad (win.map whole).nL (by decide))
      (win.map whole).cut (tx.map whole) (ta.map whole) (tb.map whole) fx fa fb
      (by omega : k ≤ 31) here (md.map bump)
      (AddSeed.get List.mem_cons_self) (d:=0) proof
    have deny := carry (Force.comp j (Force.comp j' bump)) no
    unfold N P at deny
    rw [rename,Stage.view,Line.rename_comp,rename] at deny
    have clash := ap deny (q (by rw [Stage.view,depth_rename] at size ⊢;exact size))
    exact (cap.cut clash).enlarge (of_decide_eq_true rfl) (by unfold cost;omega)
  change Pf Γ P _
  change depth P ≤ _ at size
  have sh : depth H ≤ 190 := entrySize hk ..
  have out : Pf (H::Γ) P (cost+10010) := by
    refine bad.impI.classical.enlarge ?_ (by omega)
    simp only [N,price,K,depth]
    omega
  refine (hit.cut out).enlarge ?_ (by unfold cost;omega)
  change max (max K (price (H.imp P))) K ≤ K
  simp only [price,K,depth]
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
