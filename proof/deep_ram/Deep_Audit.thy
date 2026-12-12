section \<open>Auditing the counted operations of the deep split\<close>
theory Deep_Audit
  imports "Mikan_RAM.Audit"
begin

text \<open>The flatness and ownership checkers keep mutable tables for one
  traversal of the call graph. A second traversal must wait until the
  first finishes, even when Isabelle checks several theories in parallel.
  The parent session has already finished the audits of the band solver.\<close>

ML \<open>
  structure Deep_Audit =
  struct
    local
      val lock = Synchronized.var "deep RAM audits" ()
    in
      fun check ctxt name = Synchronized.change lock (fn () =>
        let
          val ctxt = Flat_Audit.indexed_axioms ctxt
          val (_, offences) = Flat_Audit.check ctxt name
          val (_, _, conflicts) = Own_Audit.check ctxt name
        in
          if null offences andalso null conflicts then ()
          else error (cat_lines (name :: offences @ conflicts))
        end)
    end
  end
\<close>

end
