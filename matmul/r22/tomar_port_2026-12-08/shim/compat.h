// Linux-only calls of rank333-f2's sources on macOS: no huge-page advice, fsync for fdatasync.
#pragma once
#include <unistd.h>
#include <sys/mman.h>
#ifndef MADV_HUGEPAGE
#define MADV_HUGEPAGE 0
#endif
static inline int fdatasync(int fd) { return fsync(fd); }

// macOS gives a secondary thread 512 KB of stack, glibc 8 MB; the search keeps a large frame in each worker.
// std::thread is replaced by a thread with a 256 MB stack and the same interface as far as the sources use it.
#include <thread>
#include <pthread.h>
#include <functional>
#include <cstdlib>
#include <exception>
namespace std {
class bigstack_thread {
  pthread_t t_{};
  bool joinable_ = false;
  static void* tramp(void* p) { auto* f = (std::function<void()>*)p; (*f)(); delete f; return nullptr; }
 public:
  bigstack_thread() noexcept = default;
  template <class F, class... A> explicit bigstack_thread(F&& f, A&&... a) {
    auto* fn = new std::function<void()>(std::bind(std::forward<F>(f), std::forward<A>(a)...));
    pthread_attr_t at; pthread_attr_init(&at); pthread_attr_setstacksize(&at, (size_t)256 << 20);
    if (pthread_create(&t_, &at, tramp, fn) != 0) abort();
    pthread_attr_destroy(&at); joinable_ = true; }
  bigstack_thread(bigstack_thread&& o) noexcept : t_(o.t_), joinable_(o.joinable_) { o.joinable_ = false; }
  bigstack_thread& operator=(bigstack_thread&& o) noexcept { if (joinable_) std::terminate(); t_ = o.t_; joinable_ = o.joinable_; o.joinable_ = false; return *this; }
  bigstack_thread(const bigstack_thread&) = delete;
  ~bigstack_thread() { if (joinable_) std::terminate(); }
  bool joinable() const noexcept { return joinable_; }
  void join() { pthread_join(t_, nullptr); joinable_ = false; }
  void detach() { pthread_detach(t_); joinable_ = false; }
  static unsigned hardware_concurrency() noexcept { return std::thread::hardware_concurrency(); }
};
}
#define thread bigstack_thread
