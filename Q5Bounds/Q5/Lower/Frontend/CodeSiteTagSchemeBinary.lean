import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeBase

/-! # Reading a paired depth and building the two implication codes -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open Trail (Fits Stage)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Probe.Logic.Special.Counter (Input Output Issue)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {L R c : Fin n} {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {α β γ : E}

open Probe.Logic.Special.Counter (chooseLabel)
open MatrixEval (E)
open MatrixEval.Coding (pair)
variable {goal : MatrixEval.P} {j : Nat} {o : Nat} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}

open Probe.Logic.Special.Counter (Known)
open DecoderArithmetic.Values (num)
open MatrixEval (op)

def key (k : Bool) := pair (.lit (if k then 1 else 0)) (pair (.var 15) (.var 16) : E)

theorem Stamp.known (p : Stamp Γ k x y i h w t z)
    (r₁ : Register st ρ 15 x) (r₂ : Register st ρ 16 y) :
    Known Γ st.slots ρ st.reg (key k) t (2^229) := by
  exact Known.pad (e:=2^229) (Known.pair (Known.lit
    (p.bit.enlarge (by decide) (by decide)) (by split <;> decide))
    (Known.pair (Known.reg r₁) (Known.reg r₂) (p.inner.enlarge (by decide) (by decide)))
    (p.outer.enlarge (by decide) (by decide))) (by decide)

theorem Stamp.input (p : Stamp Γ k x y i h w t z)
    (r₁ : Register st ρ 15 x) (r₂ : Register st ρ 16 y) :
    Input Γ st ρ (key k) t := by
  refine ⟨AddSeed.pad p.nt (by decide),?_⟩
  intro o Θ g e
  refine ⟨(p.map e).known (r₁.map g) (r₂.map g),?_⟩
  intro b Ξ k j q
  exact ((p.map e).map j).known (((r₁.map g).map k).push q (by decide))
    (((r₂.map g).map k).push q (by decide))

private theorem Placed.prem (a : Placed Γ G Λ S st ρ L r R l M c v)
    (p : Stamp Γ k x y i h w t z)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (l₁ : Tree Γ st.slots ρ st.reg (.var j) u 3) {j' : Nat}
    (l₂ : Tree Γ st.slots ρ st.reg (.var j') b 3)
    (fl : j ≠ 11) (fr : j' ≠ 11)
    (go : ∀ {Θ : List (HF.Formula n)}, Force.extend id Γ Θ →
      Pf Θ (body k (S 2) (S 4) (S 3) y u b) 120 → Fits Θ (st.view ρ goal) d) :
    Fits Γ (st.view ρ (.imp (testBody (if k then 1 else 0) (.var 16) (.var j) (.var j')) goal))
      (max d (2^232+25000)+6) := by
  cases pos with | reg rp _ =>
    cases dep with | reg rd _ =>
      refine a.premise false (p.input rp rd) (Input.reg l₁ fl) (Input.reg l₂ fr) ?_
      intro Δ e child
      let q := p.map e
      exact go e (fromBodyRow (k:=k) (q.bit.enlarge (by decide) le_rfl)
        (q.outer.enlarge (by decide) le_rfl) (q.inner.enlarge (by decide) le_rfl) child)

structure Arrow (Γ : List (HF.Formula n)) (x y a : Fin n) : Prop where
  dst : AddSeed.Pf Γ (number a) 0
  parts : ∃ bar p, AddSeed.Pf Γ (number bar) 0 ∧ AddSeed.Pf Γ (numeralF bar 7) 0 ∧
    AddSeed.Pf Γ (number p) 0 ∧ AddSeed.Pf Γ (pairF x y p) 0 ∧ AddSeed.Pf Γ (pairF bar p a) 0

theorem Arrow.map (q : Arrow Γ x y a) (i : Force.extend g Γ Θ) :
    Arrow Θ (g x) (g y) (g a) := by
  obtain ⟨bar,p,h,b,t,w,v⟩ := q.parts
  have l := DecoderArithmetic.Values.carry i b
  have u := DecoderArithmetic.Values.carry i w
  have c := DecoderArithmetic.Values.carry i v
  rw [Line.rename_num] at l
  rw [Line.rename_pair] at u c
  exact ⟨num i q.dst,g bar,g p,num i h,l,num i t,u,c⟩

theorem Arrow.tree (q : Arrow Γ x y a) (left : Tree Γ st.slots ρ st.reg α x 3)
    (right : Tree Γ st.slots ρ st.reg β y 3) :
    Tree Γ st.slots ρ st.reg (op 7 α β) a 16 := by
  obtain ⟨bar,p,h,b,t,w,v⟩ := q.parts
  exact .node (AddSeed.pad q.dst (by decide)) (AddSeed.pad v (by decide))
    (litTree h b (by decide))
    (.node (AddSeed.pad t (by decide)) (AddSeed.pad w (by decide))
      (left.raise (by decide)) (right.raise (by decide)))

theorem arrowAt (A : Base Γ) (nx : AddSeed.Pf Γ (number x) 512) (ny : AddSeed.Pf Γ (number y) 512)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ → ∀ z,
      Arrow Θ (g x) (g y) z → Fits Θ (st.view (g ∘ ρ) goal) d) :
    Fits Γ (st.view ρ goal) (d+3400+3400+50000) := by
  refine labelAt (goal:=goal) (st:=st) (ρ:=ρ) (d:=d+3400+3400) (j:=7) A (by decide) ?_
  intro o Θ g a h nh tag
  refine pairAt (goal:=goal) (st:=st) (ρ:=g ∘ ρ) (d:=d+3400) (A.map a) (num a nx) (num a ny) ?_
  intro s Ξ f b p np inner
  refine pairAt (goal:=goal) (st:=st) (ρ:=f ∘ g ∘ ρ) (d:=d) (A.map (Force.comp a b)) (AddSeed.pad (num b nh) (by decide))
    (AddSeed.pad np (by decide)) ?_
  intro u Ω j c z nz outer
  have l := Force.comp b c
  have t := DecoderArithmetic.Values.carry l tag
  have v := DecoderArithmetic.Values.carry c inner
  rw [Line.rename_num] at t
  rw [Line.rename_pair] at v
  have nh' := num l nh
  have np' := num c np
  have final := go (Force.comp a l) z ⟨nz,_,_,nh',t,np',v,outer⟩
  exact final

variable {x₁ x₂ y₁ y₂ : Fin n}

private def emitImp (k : Bool) := writeBody (if k then 1 else 0)
  (op 7 (.var 17 : E) (.var 19)) (op 7 (.var 18 : E) (.var 20))

private theorem Placed.arrows (run : Placed Γ G Λ S st ρ L r R l M c v)
    (p : Stamp Γ k x y i h w t z)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (a₁ : Tree Γ st.slots ρ st.reg (.var 17) x₁ 3)
    (b₁ : Tree Γ st.slots ρ st.reg (.var 18) y₁ 3)
    (a₂ : Tree Γ st.slots ρ st.reg (.var 19) x₂ 3)
    (b₂ : Tree Γ st.slots ρ st.reg (.var 20) y₂ 3)
    (left : Pf Γ (body k (S 2) (S 4) (S 3) y x₁ y₁) 120)
    (right : Pf Γ (body k (S 2) (S 4) (S 3) y x₂ y₂) 120)
    (l₁ : Arrow Γ x₁ x₂ a) (l₂ : Arrow Γ y₁ y₂ b) :
    Fits Γ (st.view ρ (emitImp k)) (2^238) := by
  obtain ⟨_,_,_,lab,_,ll,lr⟩ := l₁.parts
  obtain ⟨_,_,_,tag,_,rl,rr⟩ := l₂.parts
  have g := stepBinary (op:=7) (by decide) run.book.basis run.book.ground
    (l₁.dst.enlarge (by decide) (by decide)) (a₁.numeric.enlarge (by decide) le_rfl)
    (a₂.numeric.enlarge (by decide) le_rfl) (lab.enlarge (by decide) le_rfl)
    (lr.enlarge (by decide) le_rfl) (ll.enlarge (by decide) le_rfl)
    (l₂.dst.enlarge (by decide) (by decide)) (b₁.numeric.enlarge (by decide) le_rfl)
    (b₂.numeric.enlarge (by decide) le_rfl) (tag.enlarge (by decide) le_rfl)
    (rr.enlarge (by decide) le_rfl) (rl.enlarge (by decide) le_rfl) left right
  exact (run.transfer p pos dep (l₁.tree (st:=st) a₁ a₂) (l₂.tree (st:=st) b₁ b₂)
    ⟨trivial,show (17:Nat) ≠ 11 by decide,show (19:Nat) ≠ 11 by decide⟩
    ⟨trivial,show (18:Nat) ≠ 11 by decide,show (20:Nat) ≠ 11 by decide⟩ g).pad (by decide)

private theorem Placed.doBinary (run : Placed Γ G Λ S st ρ L r R l M c v)
    (p : Stamp Γ k x y i h w t z)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (a₁ : Tree Γ st.slots ρ st.reg (.var 17) x₁ 3)
    (b₁ : Tree Γ st.slots ρ st.reg (.var 18) y₁ 3)
    (a₂ : Tree Γ st.slots ρ st.reg (.var 19) x₂ 3)
    (b₂ : Tree Γ st.slots ρ st.reg (.var 20) y₂ 3) :
    Fits Γ (st.view ρ (binaryTest (if k then 1 else 0))) (2^240) := by
  let nxt := testBody (if k then 1 else 0) (.var 16) (.var 19) (.var 20)
  refine (run.prem (d:=2^239+8) (goal:=.imp nxt (emitImp k)) p pos dep a₁ b₁
    (by decide) (by decide) ?_).pad (by decide)
  intro Ξ e left
  refine ((run.map e).prem (d:=2^239) (goal:=emitImp k) (p.map e) (pos.map e) (dep.map e)
    (a₂.map e) (b₂.map e) (by decide) (by decide) ?_).pad (by decide)
  intro Ω j right
  let i := Force.comp e j
  have A := run.book.basis.map i
  refine (arrowAt (d:=2^238+56800) A (num i a₁.numeric) (num i a₂.numeric) ?_).pad (by decide)
  intro o Θ g r₁ a l₁
  let l := Force.comp i r₁
  refine arrowAt (d:=2^238) (run.book.basis.map l) (num l b₁.numeric) (num l b₂.numeric) ?_
  intro o' Θ' g' r₂ b l₂
  let h := Force.comp r₁ r₂
  let k := Force.comp i h
  have v := carry (Force.comp j h) left
  have w := carry h right
  rw [bodyMap] at v w
  exact (run.map k).arrows (p.map k) (pos.map k) (dep.map k)
    (a₁.map k) (b₁.map k) (a₂.map k) (b₂.map k) v w (l₁.map r₂) l₂

private theorem binaryAt (run : Placed Γ G Λ S st ρ L r R l M c v)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (a₁ : Tree Γ st.slots ρ st.reg (.var 17) x₁ 3)
    (b₁ : Tree Γ st.slots ρ st.reg (.var 18) y₁ 3)
    (a₂ : Tree Γ st.slots ρ st.reg (.var 19) x₂ 3)
    (b₂ : Tree Γ st.slots ρ st.reg (.var 20) y₂ 3) (k : Bool) :
    Fits Γ (st.view ρ (binaryTest (if k then 1 else 0))) (2^241) := by
  refine (withStamp (d:=2^240) run.book.basis k pos.numeric dep.numeric ?_).pad (by decide)
  intro o Θ g e i h w t z stamp
  exact (run.map e).doBinary stamp (pos.map e) (dep.map e)
    (a₁.map e) (b₁.map e) (a₂.map e) (b₂.map e)

theorem binary : Branch G Λ binaryTest := by
  intro n Γ S L r R l M c v a ρ lim k m Δ g i x y u w z p nx ny nu nw nz np
  let b := ((a.place lim).map i).push x 15 (by decide)
  let b' := (b.push y 16 (by decide)).push u 17 (by decide)
  let j := ((b'.push w 18 (by decide)).push z 19 (by decide)).push p 20 (by decide)
  exact binaryAt (x:=x) (y:=y) (x₁:=u) (y₁:=w) (x₂:=z) (y₂:=p) j
    (.reg ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ nx.num.arithmetic)
    (.reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ ny.num.arithmetic)
    (.reg ⟨.there (.there (.there .here)),rfl,rfl⟩ nu.num.arithmetic)
    (.reg ⟨.there (.there .here),rfl,rfl⟩ nw.num.arithmetic)
    (.reg ⟨.there .here,rfl,rfl⟩ nz.num.arithmetic)
    (.reg ⟨.here,rfl,rfl⟩ np.num.arithmetic) k

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
