import TimeTravelZF.CertificateVaryingValue

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Varying
open Program Stopping Coding PRLogic
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open ArithTransfer Rows
open Source.Quote (addr)
open Traversal (Rules)
open Aux.Union (tail)
variable {n m k : Nat} {Γ : Ctx} {A B : Signed.Formula} {f : Rules}
open Scan (cons)
open Scan.MP (fstNode sndNode)
open TreeScan.Travel.Inputs
open TupleCode (call first rest firstEval restEval predEval binaryEval)
open Pattern (eval consEval numeralEval)
open Traversal (choose select)
variable {d : Bool} {ρ : Fin n → Nat} {x y z : Term n} {s a b : Nat}
open AddressCode (ctxCode extend one oneEq quoted quotedValue cell cellEq label labelEq pairEq unpack unpackEq)
variable {C D : F} {u v : Tree} {w l r : Term n}

open Descend
open Der (openBoth)
open AddressCode (liftO liftN liftOEq liftNEq pack packValue witness witnessEq witnessN witnessNEq)
variable {Δ : Ctx} {t : Tree}
open F Relation
variable {i : Num}

open BinderCode
variable {I : Type} {env : I → Fin n → Nat} {G H : I → Ctx} {U V : I → Tree}

open Der

open Agreement
variable {P Q : I → F} {K : I → Nat}

variable {L M : I → Nat}

variable {T S : I → Num}

theorem Numbers.shifted (t : Numbers env T) :
    Numbers env (fun j => subTerm nextVar (T j)) := by
  obtain ⟨x,e⟩ := t
  refine ⟨.binary LiftNumber.numP x (.numeral 0),fun j => ?_⟩
  have h : LiftNumber.bump 0 = nextVar := by funext i; simp [LiftNumber.bump,nextVar]
  rw [binaryEval,e,numeralEval,LiftNumber.numValue,h]

namespace Forms
theorem bankSupply (a : Values env K) (b : Numbers env T) :
    UniformTree env (fun j => .bankSupply (K j) (T j)) := by
  intro G g
  obtain ⟨x,p⟩ := a.literal
  obtain ⟨y,q⟩ := b.quoted
  obtain ⟨w,h⟩ := g
  exact ⟨cell 0 (label 23 (AddressCode.pair x y)) w
    AddressCode.nil AddressCode.nil,fun j =>
    cellEq 0 (labelEq 23 (pairEq (p j) (q j))) (h j) (numeralEval _ _) (numeralEval _ _)⟩

theorem rowDown (a : Values env K) (b : Values env L) (c : Numbers env T) :
    UniformTree env (fun j => .rowDown (K j) (L j) (T j)) := by
  intro G g
  obtain ⟨x,p⟩ := a.literal
  obtain ⟨y,q⟩ := b.literal
  obtain ⟨z,r⟩ := c.quoted
  obtain ⟨w,h⟩ := g
  exact ⟨cell 0 (label 24 (AddressCode.pair x (AddressCode.pair y z))) w
    AddressCode.nil AddressCode.nil,fun j =>
    cellEq 0 (labelEq 24 (pairEq (p j) (pairEq (q j) (r j)))) (h j) (numeralEval _ _) (numeralEval _ _)⟩

theorem rowUp (a : Values env K) (b : Numbers env T) (c : Numbers env S) :
    UniformTree env (fun j => .rowUp (K j) (T j) (S j)) := by
  intro G g
  obtain ⟨x,p⟩ := a.literal
  obtain ⟨y,q⟩ := b.quoted
  obtain ⟨z,r⟩ := c.quoted
  obtain ⟨w,h⟩ := g
  exact ⟨cell 0 (label 25 (AddressCode.pair x (AddressCode.pair y z))) w
    AddressCode.nil AddressCode.nil,fun j =>
    cellEq 0 (labelEq 25 (pairEq (p j) (pairEq (q j) (r j)))) (h j) (numeralEval _ _) (numeralEval _ _)⟩

theorem predCases (a : Numbers env T) :
    UniformTree env (fun j => .predCases (T j)) := by
  intro G g
  obtain ⟨x,p⟩ := a.quoted
  obtain ⟨w,h⟩ := g
  exact ⟨cell 0 (label 30 x) w
    AddressCode.nil AddressCode.nil,fun j =>
    cellEq 0 (labelEq 30 (p j)) (h j) (numeralEval _ _) (numeralEval _ _)⟩

theorem makeGap (a : Numbers env T) (b : Numbers env S) :
    UniformTree env (fun j => .makeGap (T j) (S j)) := by
  intro G g
  obtain ⟨x,p⟩ := a.quoted
  obtain ⟨y,q⟩ := b.quoted
  obtain ⟨w,h⟩ := g
  exact ⟨cell 0 (label 31 (AddressCode.pair x y)) w
    AddressCode.nil AddressCode.nil,fun j =>
    cellEq 0 (labelEq 31 (pairEq (p j) (q j))) (h j) (numeralEval _ _) (numeralEval _ _)⟩

theorem readGap (a : Numbers env T) (b : Numbers env S) :
    UniformTree env (fun j => .readGap (T j) (S j)) := by
  intro G g
  obtain ⟨x,p⟩ := a.quoted
  obtain ⟨y,q⟩ := b.quoted
  obtain ⟨w,h⟩ := g
  exact ⟨cell 0 (label 32 (AddressCode.pair x y)) w
    AddressCode.nil AddressCode.nil,fun j =>
    cellEq 0 (labelEq 32 (pairEq (p j) (q j))) (h j) (numeralEval _ _) (numeralEval _ _)⟩
end Forms

end TimeTravelZF.Arithmetic.Certificate.Varying