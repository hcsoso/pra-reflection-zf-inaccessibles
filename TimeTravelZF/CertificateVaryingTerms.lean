import TimeTravelZF.CertificateVaryingExtract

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

namespace TermCode
variable {p o : Nat} {q : Num}

open Aux.Trace
variable {op : Op} {i₁ i₂ : Num} {T S : I → Num}

variable {W : I → Tree}

variable {e : Engine}

namespace Finish
theorem readAddress (op : Op) (p : Nat) :
    Address (@vars false p op) ctx (fun j => j.readEnd.erase) := by
  have h := context (d := false) (p := p) (op := op)
  have args := pairContext (d := false) (p := p) (op := op)
  suffices u : UniformTree (@vars false p op) (fun j => j.readEnd.erase) from u h
  cases op <;> replay_tree h
  all_goals first | exact args.left.identity | exact args.right.identity

theorem giveAddress (op : Op) (p : Nat) :
    Address (@vars true p op) ctx (fun j => j.giveEnd.erase) := by
  have h := context (d := true) (p := p) (op := op)
  have args := pairContext (d := true) (p := p) (op := op)
  suffices u : UniformTree (@vars true p op) (fun j => j.giveEnd.erase) from u h
  cases op <;> replay_tree h
  all_goals first | exact args.left.identity | exact args.right.identity

theorem ends (op : Op) (p : Nat) : Ends op p :=
  ⟨readAddress op p,giveAddress op p⟩
end Finish

/-- One primitive recursive program generates both transfer directions for
all arithmetic terms, including arbitrarily nested binary operations. -/
theorem uniform : ∃ f : Rules, ∀ t, Both f t :=
  traversal (fun op p _ => Finish.ends op p)

end TermCode
end TimeTravelZF.Arithmetic.Certificate.Varying