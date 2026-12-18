import Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareBlock

/-! # A prepared row of forcing names

This is the open set formula for a condition and the seven names of
the prepared row. The order laws and foundation are separate deductions.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepare
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Line.Ground (inductionF invariantF premise readout)
open private Assembly.pair Assembly.testBound Assembly.readoutDepth Assembly.premiseDepth
  from Q5Bounds.Q5.Lower.Frontend.CodeSetAssemblePrice

abbrev Form := HF.Formula 12
def site : Form := rename (three 1 2 3) Link.orderF
def checked : Form := rename (three 4 11 11) GraphKit.Checks.formula
def valid : Form := .mem 0 1
def live (i : Fin 12) : Form := .mem i 3
def fixedNames : Form := andF (live 4) (andF (live 5) (andF (live 6) (live 7)))
def rowNames : Form := andF (live 8) (andF (live 9) (live 10))
def forced (p : HF.Formula 8) : Form :=
  rename (Link.rowFields Fin.castSucc) (Restricted.test atomic p)
def induction : Form :=
  rename (Link.fixedFields Fin.castSucc) (Restricted.test atomic (inductionF (invariantF Line.acceptable)))
def reflexive : Form := rename (two 1 2) Line.Ground.reflF
def transitive : Form := rename (two 1 2) Leaf.transF
def self : Form := entry 2 0 0

def prepared : Form :=
  andF site <| andF checked <| andF valid <| andF fixedNames <| andF rowNames <|
  andF (forced (premise Line.acceptable)) (forced readout)

private theorem siteDepth : depth site ≤ 760 := by
  have e : depth (andF site (andF checked fixedNames)) ≤ 760 := Link.data_depth
  rw [depth_and] at e
  omega

private theorem preparedDepth : depth prepared ≤ H + 18 := by
  have a := Assembly.testBound (Link.rowFields Fin.castSucc) (Assembly.premiseDepth Line.acceptable_depth)
  have b := Assembly.testBound (Link.rowFields Fin.castSucc) Assembly.readoutDepth
  have u : depth checked ≤ 430 := (depth_rename _ _).le.trans GraphKit.Checks.small
  have v : depth valid ≤ 1 := by decide
  have x : depth fixedNames ≤ 16 := by decide
  have y : depth rowNames ≤ 16 := by decide
  exact (Assembly.pair siteDepth (Assembly.pair u (Assembly.pair v
    (Assembly.pair x (Assembly.pair y (Assembly.pair a b)))))).trans (by decide)

theorem preparedPrice : price prepared + 128 ≤ K :=
  Assembly.cap preparedDepth (by decide)

theorem blockPrice : price (eleven prepared) + 128 ≤ K := by
  apply Assembly.cap (k:=H+51) _ (by decide)
  rw [elevenDepth]
  exact Nat.add_le_add_right preparedDepth 33

abbrev Proof (Γ : List Form) (p : Form) (d : Nat) := Deriv Γ p K d

structure Facts (Γ : List Form) (d : Nat) : Prop where
  order : Proof Γ site d
  input : Proof Γ checked d
  condition : Proof Γ valid d
  fixed : Proof Γ fixedNames d
  i : Proof Γ (live 8) d
  j : Proof Γ (live 9) d
  s : Proof Γ (live 10) d
  check : Proof Γ (forced (premise Line.acceptable)) d
  out : Proof Γ (forced readout) d

variable {Γ : List Form} {p q : Form} {d : Nat}

private structure Paid (Γ : List Form) (p : Form) (d : Nat) : Prop where
  pf : Proof Γ p d
  rank : price p ≤ K

private theorem Paid.split (h : Paid Γ (andF p q) d) :
    Paid Γ p (d+24) ∧ Paid Γ q (d+24) := by
  have e := h.rank
  simp only [price,depth_and] at e
  exact ⟨⟨h.pf.left h.rank,by unfold price; omega⟩,
    ⟨h.pf.right h.rank,by unfold price; omega⟩⟩

private theorem Paid.take (h : Paid Γ p d) (budget : d ≤ 192) : Proof Γ p 192 :=
  h.pf.enlarge le_rfl budget

theorem openRow : Facts (prepared :: Γ) 192 := by
  have row : Paid (prepared :: Γ) prepared 0 :=
    ⟨(Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl,
      (Nat.le_add_right _ 128).trans preparedPrice⟩
  obtain ⟨ord,t⟩ := Paid.split row
  obtain ⟨input,t⟩ := Paid.split t
  obtain ⟨valid,t⟩ := Paid.split t
  obtain ⟨names,t⟩ := Paid.split t
  obtain ⟨extra,t⟩ := Paid.split t
  obtain ⟨check,out⟩ := Paid.split t
  obtain ⟨i,t⟩ := Paid.split extra
  obtain ⟨j,s⟩ := Paid.split t
  exact ⟨ord.take (by decide),input.take (by decide),valid.take (by decide),names.take (by decide),
    i.take (by decide),j.take (by decide),s.take (by decide),check.take (by decide),out.take (by decide)⟩

private theorem joinData {p q r t : Form} (a : Proof Γ p d) (b : Proof Γ q d)
    (c : Proof Γ r d) (eq : t = andF p (andF q r)) (small : depth t ≤ 760) :
    Proof Γ t (d+48) := by
  subst t
  have cap : price (andF p (andF q r)) ≤ K :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 small) 24).trans (by decide)
  have sub : price (andF q r) ≤ K := by
    rw [price,depth_and] at cap
    unfold price; omega
  exact (a.andI (b.andI c sub) cap).enlarge le_rfl (by omega)

theorem Facts.data (f : Facts Γ d) : Proof Γ Link.dataF (d+48) :=
  joinData f.order f.input f.fixed rfl Link.data_depth

end Q5Bounds.Frontend.SetProof.Prepare
end
