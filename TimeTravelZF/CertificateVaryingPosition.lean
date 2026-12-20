import TimeTravelZF.CertificateVaryingSlots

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

theorem Values.fixedValue (env : I → Fin n → Nat) (x : Nat) :
    Values env (fun _ => x) := Values.const x

theorem Values.literal (v : Values env K) :
    Values env (fun j => program (Source.Quote.lit (K j))) := by
  obtain ⟨x,e⟩ := v
  refine ⟨.unary SourceProgram.literal x,fun j => ?_⟩
  change SourceProgram.literal.eval (Fin.cases (eval (env j) x) Fin.elim0) = _
  rw [e,SourceProgram.literalEq]

theorem Values.entry (f : Values env K) (p : Values env L) (q : Values env M) :
    Forms env (fun j => Relation.entry (K j) (L j) (M j)) := by
  refine Values.atoms (ZF.Omega.entry 0 1 2)
    (fun j => ZF.push (K j) (ZF.push (L j) (ZF.push (M j) id))) ?_
  rintro (_|_|_|k)
  · exact f
  · exact p
  · exact q
  · exact Values.const k

theorem Values.memberAt (p : Values env K) (q : Values env L) :
    Forms env (fun j => F.mem (K j) (L j)) := (p.paired q).tag 1
theorem Values.before (p : Values env K) (q : Values env L) :
    Forms env (fun j => F.prec (K j) (L j)) := (p.paired q).tag 2

namespace Forms
theorem atIndex (p : Forms env P) (i : Values env K)
    (q : Forms env (fun j => (P j).inst (K j))) (u : UniformTree env U) :
    UniformTree env (fun j => .instanceAt (P j) (K j) (U j)) := by
  intro G g
  obtain ⟨l,a⟩ := u (q.neg.add g)
  obtain ⟨x,e⟩ := p
  obtain ⟨y,f⟩ := i.literal
  obtain ⟨z,c⟩ := g
  exact ⟨one 7 (AddressCode.pair (quoted x) y) z l, fun j =>
    oneEq 7 (pairEq (quotedValue (e j)) (f j)) (c j) (a j)⟩

theorem cover (p : Values env K) (q : Values env L) :
    UniformTree env (fun j => .cover (K j) (L j)) := by
  intro G g
  obtain ⟨x,e⟩ := p.literal
  obtain ⟨y,f⟩ := q.literal
  obtain ⟨z,c⟩ := g
  exact ⟨cell 0 (label 12 (AddressCode.pair x y)) z AddressCode.nil AddressCode.nil,fun j =>
    cellEq 0 (labelEq 12 (pairEq (e j) (f j))) (c j) (numeralEval _ _) (numeralEval _ _)⟩

theorem commonRoof (p : Values env K) (q : Values env L) :
    UniformTree env (fun j => .commonRoof (K j) (L j)) := by
  intro G g
  obtain ⟨x,e⟩ := p.literal
  obtain ⟨y,f⟩ := q.literal
  obtain ⟨z,c⟩ := g
  exact ⟨cell 0 (label 17 (AddressCode.pair x y)) z AddressCode.nil AddressCode.nil,fun j =>
    cellEq 0 (labelEq 17 (pairEq (e j) (f j))) (c j) (numeralEval _ _) (numeralEval _ _)⟩
end Forms

end TimeTravelZF.Arithmetic.Certificate.Varying