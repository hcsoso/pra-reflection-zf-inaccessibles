import TimeTravelZF.BoundaryUniverseProof
import TimeTravelZF.AuxTree
set_option autoImplicit false
namespace TimeTravelZF.Aux
open F

/-- Only the two numerical variables used by the bank proof can occur
in a least-number request. All other leaves impose no condition. -/
def Allowed : Tree → Prop
  | .least A t => A = Rows.failure (.var 0) ∧ (t = .var 0 ∨ t = .var 1)
  | .cut _ l r | .split _ _ l r => Allowed l ∧ Allowed r
  | .keep _ l | .unpack _ _ l | .doubleNeg _ l | .witness _ l
  | .instanceAt _ _ l | .witnessN _ l | .instanceN _ _ l => Allowed l
  | _ => True

/-- A derivation of the original sequent with a certificate for every
subtree. The logical constructors propagate both child certificates. -/
abbrev Bounded (n m : Nat) (g : Ctx) := {d : Der n m g // Allowed d.erase}

namespace Bounded

def clash {n m Γ A} (h0 : A ∈ Γ) (h1 : F.neg A ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.clash n m Γ A h0 h1, by simp only [Der.erase,Allowed]⟩

def keep {n m Γ Δ} (h0 : (∀ A ∈ Δ, A ∈ Γ)) (h1 : Bounded n m Δ) :
    Bounded n m Γ :=
  ⟨@Der.keep n m Γ Δ h0 h1.val, by simp only [Der.erase,Allowed]; exact h1.property⟩

def cut {n m Γ A} (h0 : F.Fits n m A) (h1 : Bounded n m (A :: Γ)) (h2 : Bounded n m (A.neg :: Γ)) :
    Bounded n m Γ :=
  ⟨@Der.cut n m Γ A h0 h1.val h2.val, by simp only [Der.erase,Allowed]; exact ⟨h1.property,h2.property⟩⟩

def unpack {n m Γ A B} (h0 : F.conj A B ∈ Γ) (h1 : Bounded n m (A :: B :: Γ)) :
    Bounded n m Γ :=
  ⟨@Der.unpack n m Γ A B h0 h1.val, by simp only [Der.erase,Allowed]; exact h1.property⟩

def split {n m Γ A B} (h0 : F.neg (.conj A B) ∈ Γ) (h1 : Bounded n m (A.neg :: Γ)) (h2 : Bounded n m (B.neg :: Γ)) :
    Bounded n m Γ :=
  ⟨@Der.split n m Γ A B h0 h1.val h2.val, by simp only [Der.erase,Allowed]; exact ⟨h1.property,h2.property⟩⟩

def doubleNeg {n m Γ A} (h0 : F.neg (.neg A) ∈ Γ) (h1 : Bounded n m (A :: Γ)) :
    Bounded n m Γ :=
  ⟨@Der.doubleNeg n m Γ A h0 h1.val, by simp only [Der.erase,Allowed]; exact h1.property⟩

def witness {n m Γ A} (h0 : F.ex A ∈ Γ) (h1 : Bounded (n+1) m (A :: Γ.map F.lift)) :
    Bounded n m Γ :=
  ⟨@Der.witness n m Γ A h0 h1.val, by simp only [Der.erase,Allowed]; exact h1.property⟩

def instanceAt {n m Γ A i} (h0 : i < n) (h1 : F.neg (.ex A) ∈ Γ) (h2 : Bounded n m ((A.inst i).neg :: Γ)) :
    Bounded n m Γ :=
  ⟨@Der.instanceAt n m Γ A i h0 h1 h2.val, by simp only [Der.erase,Allowed]; exact h2.property⟩

def witnessN {n m Γ A} (h0 : F.exN A ∈ Γ) (h1 : Bounded n (m+1) (A :: Γ.map F.liftN)) :
    Bounded n m Γ :=
  ⟨@Der.witnessN n m Γ A h0 h1.val, by simp only [Der.erase,Allowed]; exact h1.property⟩

def instanceN {n m Γ A t} (h0 : width t ≤ m) (h1 : F.neg (.exN A) ∈ Γ) (h2 : Bounded n m ((A.instN t).neg :: Γ)) :
    Bounded n m Γ :=
  ⟨@Der.instanceN n m Γ A t h0 h1 h2.val, by simp only [Der.erase,Allowed]; exact h2.property⟩

def trans {n m Γ i j k} (h0 : F.prec i j ∈ Γ) (h1 : F.prec j k ∈ Γ) (h2 : F.neg (.prec i k) ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.trans n m Γ i j k h0 h1 h2, by simp only [Der.erase,Allowed]⟩

def edge {n m Γ i j} (h0 : F.mem i j ∈ Γ) (h1 : F.neg (.prec i j) ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.edge n m Γ i j h0 h1, by simp only [Der.erase,Allowed]⟩

def cover {n m Γ i b} (h0 : F.roof b ∈ Γ) (h1 : F.prec i b ∈ Γ) (h2 : F.neg (.mem i b) ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.cover n m Γ i b h0 h1 h2, by simp only [Der.erase,Allowed]⟩

def eqMember {n m Γ i j b} (h0 : F.eq i j ∈ Γ) (h1 : F.mem j b ∈ Γ) (h2 : F.neg (.mem i b) ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.eqMember n m Γ i j b h0 h1 h2, by simp only [Der.erase,Allowed]⟩

def refl {n m Γ i} (h0 : F.neg (.eq i i) ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.refl n m Γ i h0, by simp only [Der.erase,Allowed]⟩

def eqContainer {n m Γ i j a} (h0 : F.eq i j ∈ Γ) (h1 : F.mem a j ∈ Γ) (h2 : F.neg (.mem a i) ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.eqContainer n m Γ i j a h0 h1 h2, by simp only [Der.erase,Allowed]⟩

def eqCoord {n m Γ i j k} (h0 : F.eq i j ∈ Γ) (h1 : F.eq i k ∈ Γ) (h2 : F.neg (.eq j k) ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.eqCoord n m Γ i j k h0 h1 h2, by simp only [Der.erase,Allowed]⟩

def commonRoof {n m Γ i j} (h0 : (common i j).neg ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.commonRoof n m Γ i j h0, by simp only [Der.erase,Allowed]⟩

def insertFailures {n m Γ i b C} (h0 : ZF.Formula.Scoped (n+1) C) (h1 : F.roof b ∈ Γ) (h2 : F.prec i b ∈ Γ) (h3 : (insertAt i b C).neg ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.insertFailures n m Γ i b C h0 h1 h2 h3, by simp only [Der.erase,Allowed]⟩

def collection {n m Γ a C} (h0 : a < n) (h1 : ZF.Formula.Scoped (n+2) C) (h2 : (collect a C).neg ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.collection n m Γ a C h0 h1 h2, by simp only [Der.erase,Allowed]⟩

def regular {n m Γ x a} (h0 : x < n) (h1 : a < n) (h2 : F.mem x a ∈ Γ) (h3 : (minimal a).neg ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.regular n m Γ x a h0 h1 h2 h3, by simp only [Der.erase,Allowed]⟩

def bankExists {n m Γ} (h0 : banks.neg ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.bankExists n m Γ h0, by simp only [Der.erase,Allowed]⟩

def bankMember {n m Γ b x} (h0 : F.bank b ∈ Γ) (h1 : F.mem x b ∈ Γ) (h2 : F.neg (.exN (.row (.var 0) x)) ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.bankMember n m Γ b x h0 h1 h2, by simp only [Der.erase,Allowed]⟩

def bankSupply {n m Γ b i} (h0 : width i ≤ m) (h1 : F.bank b ∈ Γ) (h2 : (supply i b).neg ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.bankSupply n m Γ b i h0 h1 h2, by simp only [Der.erase,Allowed]⟩

def rowDown {n m Γ x y i} (h0 : width i ≤ m) (h1 : F.row i x ∈ Γ) (h2 : F.mem y x ∈ Γ) (h3 : (lowerRow i y).neg ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.rowDown n m Γ x y i h0 h1 h2 h3, by simp only [Der.erase,Allowed]⟩

def rowUp {n m Γ x i j} (h0 : width j ≤ m) (h1 : F.row i x ∈ Γ) (h2 : F.lt j i ∈ Γ) (h3 : (supply j x).neg ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.rowUp n m Γ x i j h0 h1 h2 h3, by simp only [Der.erase,Allowed]⟩

def calculate {n m Γ a b} (h0 : Calculation Γ a b) (h1 : F.neg (.numEq a b) ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.calculate n m Γ a b h0 h1, by simp only [Der.erase,Allowed]⟩

def nonzero {n m Γ a} (h0 : Calculation Γ (.succ a) .zero) :
    Bounded n m Γ :=
  ⟨@Der.nonzero n m Γ a h0, by simp only [Der.erase,Allowed]⟩

def rowEq {n m Γ a b x} (h0 : F.row a x ∈ Γ) (h1 : Calculation Γ a b) (h2 : F.neg (.row b x) ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.rowEq n m Γ a b x h0 h1 h2, by simp only [Der.erase,Allowed]⟩

def predCases {n m Γ i} (h0 : width i ≤ m) (h1 : (numEq i .zero).neg ∈ Γ) (h2 : (exN (numEq (subTerm nextVar i) (.succ (.var 0)))).neg ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.predCases n m Γ i h0 h1 h2, by simp only [Der.erase,Allowed]⟩

def makeGap {n m Γ i j} (h0 : width i ≤ m) (h1 : width j ≤ m) (h2 : F.lt i j ∈ Γ) (h3 : (gap i j).neg ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.makeGap n m Γ i j h0 h1 h2 h3, by simp only [Der.erase,Allowed]⟩

def readGap {n m Γ i j} (h0 : width i ≤ m) (h1 : width j ≤ m) (h2 : gap i j ∈ Γ) (h3 : (F.lt i j).neg ∈ Γ) :
    Bounded n m Γ :=
  ⟨@Der.readGap n m Γ i j h0 h1 h2 h3, by simp only [Der.erase,Allowed]⟩

def minimum0 {n m Γ}
    (fit : F.Fits n (m+1) (Rows.failure (.var 0)))
    (widthOk : width (.var 0) ≤ m)
    (hit : (Rows.failure (.var 0)).instN (.var 0) ∈ Γ)
    (deny : (leastNumber (Rows.failure (.var 0))).neg ∈ Γ) : Bounded n m Γ :=
  ⟨Der.least fit widthOk hit deny, by simp [Der.erase,Allowed]⟩

def minimum1 {n m Γ}
    (fit : F.Fits n (m+1) (Rows.failure (.var 0)))
    (widthOk : width (.var 1) ≤ m)
    (hit : (Rows.failure (.var 0)).instN (.var 1) ∈ Γ)
    (deny : (leastNumber (Rows.failure (.var 0))).neg ∈ Γ) : Bounded n m Γ :=
  ⟨Der.least fit widthOk hit deny, by simp [Der.erase,Allowed]⟩

end Bounded
end TimeTravelZF.Aux
