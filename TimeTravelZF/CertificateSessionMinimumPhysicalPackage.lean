import TimeTravelZF.CertificateSessionMinimumPhysicalGate

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical
open Program PRLogic PRA Parameter
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session
set_option maxHeartbeats 600000

/-- Choose the catalogue reader and the four entry compilers before
    choosing the bound or supplying a scanner certificate. -/
theorem prepareInput (k reserve : Nat) (z : Uniform.Fields) (ticket reply : Term 2)
    (orig : Term 29) (scan : Term 2) (code : Term 2 → Term 2) :
    ∃ b : Setup, b.k = k ∧ b.z = z ∧ b.ticket = ticket ∧ b.reply = reply ∧
      b.orig = orig ∧ b.scan = scan ∧ b.scannerProof = code ∧
      reserve ≤ b.reserve ∧ reserveFor b.k ≤ b.reserve ∧
      Encodes b.raw ∧ b.C.Fueled b.session := by
  obtain ⟨raw,h⟩ := hasInput
  obtain ⟨C,e⟩ := uniformCodes k
  let b : Setup := ⟨k,C,z,ticket,reply,orig,raw,scan,.zero 2,code,max reserve (reserveFor k)⟩
  exact ⟨b,rfl,rfl,rfl,rfl,rfl,rfl,rfl,Nat.le_max_left _ _,Nat.le_max_right _ _,h,
    e b.session rfl⟩

namespace Setup
variable (b : Setup) (B : Program 2)

/-- Each checker gets exactly the frame used by the return derivation.
    The last conjunct concerns evaluation on genuine inputs. -/
theorem prepareReturn (h : reserveFor b.k ≤ b.reserve)
    (compiled : b.C.Fueled b.session) (r : Encodes b.raw) (fits : b.limit B h)
    (code : Expressible b.scannerProof) :
    ∃ F, (b.install B).valid F ∧
      Nonempty (((b.install B).body F).OpenCase b.k) ∧
      Catalogue.Synchronized (searchPorts b.k b.C b.ports ((b.install B).selected F)) b.k := by
  obtain ⟨F,v,o⟩ := existsEscape (b := b.install B) code
  exact ⟨F,v,o,b.agrees B h compiled r fits F⟩

end Setup
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical
