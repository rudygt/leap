//! `Std.Net` addresses: Lean's `runtime/uv/net_addr.cpp`. An `IPv4Addr` is its four octets (an array of `UInt8`), an
//! `IPv6Addr` its eight segments (`UInt16`); an `IPAddr` and a `SocketAddress` tag 0 for IPv4 and 1 for IPv6, a socket
//! address's fields its address and its port (a `UInt16`).
use super::ffi::*;
use crate::obj::*;
use crate::prims::array::mk_array;
use crate::prims::io::{invalid_argument, ok, some};
use crate::typed::Erased;
use libc::{c_char, in6_addr, in_addr, sockaddr, sockaddr_in, sockaddr_in6, sockaddr_storage, AF_INET, AF_INET6};
use std::ffi::{CStr, CString};

pub(crate) fn ipv4_to_in_addr(a: O) -> in_addr {
    let mut s = 0u32;
    for i in 0..4 {
        s |= (unbx(unsafe { array_get(a, i) }) as u8 as u32) << ((3 - i) * 8);
    }
    in_addr { s_addr: s.to_be() }
}
pub(crate) fn ipv6_to_in6_addr(a: O) -> in6_addr {
    let mut out = in6_addr { s6_addr: [0; 16] };
    for i in 0..8 {
        let seg = (unbx(unsafe { array_get(a, i) }) as u16).to_be_bytes();
        out.s6_addr[2 * i] = seg[0];
        out.s6_addr[2 * i + 1] = seg[1];
    }
    out
}
pub(crate) fn in_addr_to_ipv4(a: &in_addr) -> O {
    let h = u32::from_be(a.s_addr);
    let v: Vec<O> = (0..4).map(|i| bx((h >> ((3 - i) * 8)) as u8 as usize)).collect();
    mk_array(&v)
}
pub(crate) fn in6_addr_to_ipv6(a: &in6_addr) -> O {
    let v: Vec<O> = (0..8).map(|i| bx(u16::from_be_bytes([a.s6_addr[2 * i], a.s6_addr[2 * i + 1]]) as usize)).collect();
    mk_array(&v)
}
fn tagged(tag: u8, v: O) -> O {
    unsafe {
        let c = alloc_ctor(tag, 1, 0);
        ctor_set(c, 0, v);
        c
    }
}
/// The `IPAddr` of an IPv4 (`AF_INET`) or IPv6 address.
pub(crate) fn ip_addr_v4(a: &in_addr) -> O {
    tagged(0, in_addr_to_ipv4(a))
}
pub(crate) fn ip_addr_v6(a: &in6_addr) -> O {
    tagged(1, in6_addr_to_ipv6(a))
}
/// `IPAddr` `a` as an address family and the bytes of its `in_addr` or `in6_addr`.
pub(crate) fn ip_addr_bytes(a: O) -> (i32, Vec<u8>) {
    unsafe {
        let ip = ctor_get(a, 0);
        if tag(a) == 0 {
            (AF_INET, ipv4_to_in_addr(ip).s_addr.to_ne_bytes().to_vec())
        } else {
            (AF_INET6, ipv6_to_in6_addr(ip).s6_addr.to_vec())
        }
    }
}
/// `IPAddr` `a` in its text form.
pub(crate) fn ip_addr_ntop(a: O) -> CString {
    let (af, bytes) = ip_addr_bytes(a);
    let mut buf = [0 as c_char; 64];
    let r = unsafe { uv_inet_ntop(af, bytes.as_ptr() as *const _, buf.as_mut_ptr(), buf.len()) };
    assert_eq!(r, 0);
    unsafe { CStr::from_ptr(buf.as_ptr()) }.to_owned()
}
fn socket_address(ip: O, port: u16) -> O {
    unsafe {
        let s = alloc_ctor(0, 1, 2);
        ctor_set(s, 0, ip);
        *(ctor_scalar(s, 1, 0) as *mut u16) = port;
        s
    }
}
/// The `sockaddr` of `SocketAddress` `a`.
pub(crate) fn to_sockaddr(a: O) -> sockaddr_storage {
    let mut out: sockaddr_storage = unsafe { std::mem::zeroed() };
    unsafe {
        let sa = ctor_get(a, 0);
        let ip = ctor_get(sa, 0);
        let port = *(ctor_scalar(sa, 1, 0) as *const u16);
        if tag(a) == 0 {
            let c = &mut out as *mut _ as *mut sockaddr_in;
            (*c).sin_addr = ipv4_to_in_addr(ip);
            (*c).sin_family = AF_INET as libc::sa_family_t;
            #[cfg(target_os = "macos")]
            { (*c).sin_len = std::mem::size_of::<sockaddr_in>() as u8; }
            (*c).sin_port = port.to_be();
        } else {
            let c = &mut out as *mut _ as *mut sockaddr_in6;
            (*c).sin6_addr = ipv6_to_in6_addr(ip);
            (*c).sin6_family = AF_INET6 as libc::sa_family_t;
            #[cfg(target_os = "macos")]
            { (*c).sin6_len = std::mem::size_of::<sockaddr_in6>() as u8; }
            (*c).sin6_port = port.to_be();
        }
    }
    out
}
/// The `SocketAddress` of an IPv4 or IPv6 `sockaddr`.
pub(crate) fn of_sockaddr(s: *const sockaddr) -> O {
    unsafe {
        if (*s).sa_family as i32 == AF_INET {
            let a = &*(s as *const sockaddr_in);
            tagged(0, socket_address(in_addr_to_ipv4(&a.sin_addr), u16::from_be(a.sin_port)))
        } else {
            let a = &*(s as *const sockaddr_in6);
            tagged(1, socket_address(in6_addr_to_ipv6(&a.sin6_addr), u16::from_be(a.sin6_port)))
        }
    }
}

/// `s` as a C string, unless it has a NUL byte.
fn c_text(s: Ref) -> Option<CString> {
    CString::new(unsafe { str_bytes(s.raw()) }).ok()
}

crate::prim! {
    /// `IPv4Addr.ofString (s : @&)`.
    pub(crate) fn pton_v4(rt, s: Ref) -> Obj {
        let mut a = in_addr { s_addr: 0 };
        Ok(unsafe { Obj::from_raw(match c_text(s) {
            Some(c) if uv_inet_pton(AF_INET, c.as_ptr(), &mut a as *mut _ as *mut _) == 0 => some(in_addr_to_ipv4(&a)),
            _ => bx(0),
        }) })
    }
}
crate::prim! {
    /// `IPv6Addr.ofString (s : @&)`.
    pub(crate) fn pton_v6(rt, s: Ref) -> Obj {
        let mut a = in6_addr { s6_addr: [0; 16] };
        Ok(unsafe { Obj::from_raw(match c_text(s) {
            Some(c) if uv_inet_pton(AF_INET6, c.as_ptr(), &mut a as *mut _ as *mut _) == 0 => some(in6_addr_to_ipv6(&a)),
            _ => bx(0),
        }) })
    }
}
fn ntop(af: i32, bytes: &[u8]) -> O {
    let mut buf = [0 as c_char; 64];
    let r = unsafe { uv_inet_ntop(af, bytes.as_ptr() as *const _, buf.as_mut_ptr(), buf.len()) };
    assert_eq!(r, 0);
    mk_string(&unsafe { CStr::from_ptr(buf.as_ptr()) }.to_string_lossy())
}
crate::prim! {
    /// `IPv4Addr.toString (a : @&)`.
    pub(crate) fn ntop_v4(rt, a: Ref) -> Obj {
        Ok(unsafe { Obj::from_raw(ntop(AF_INET, &ipv4_to_in_addr(a.raw()).s_addr.to_ne_bytes())) })
    }
}
crate::prim! {
    /// `IPv6Addr.toString (a : @&)`.
    pub(crate) fn ntop_v6(rt, a: Ref) -> Obj {
        Ok(unsafe { Obj::from_raw(ntop(AF_INET6, &ipv6_to_in6_addr(a.raw()).s6_addr)) })
    }
}
crate::prim! {
    /// `Std.Net.interfaceAddresses`: `InterfaceAddress` { name, physicalAddress, address, netmask; isInternal } of
    /// every IPv4 and IPv6 address.
    pub(crate) fn interface_addresses(rt, _w: Erased) -> Obj {
        let mut info: *mut uv_interface_address_t = std::ptr::null_mut();
        let mut count = 0;
        if unsafe { uv_interface_addresses(&mut info, &mut count) } != 0 {
            return invalid_argument("failed to get interface addresses");
        }
        let mut out = Vec::new();
        for i in 0..count as usize {
            unsafe {
                let it = &*info.add(i);
                let family = it.address.v4.sin_family as i32;
                let (addr, mask) = if family == AF_INET {
                    (ip_addr_v4(&it.address.v4.sin_addr), ip_addr_v4(&it.netmask.v4.sin_addr))
                } else if family == AF_INET6 {
                    (ip_addr_v6(&it.address.v6.sin6_addr), ip_addr_v6(&it.netmask.v6.sin6_addr))
                } else {
                    continue;
                };
                let mac: Vec<O> = it.phys_addr.iter().map(|b| bx(*b as u8 as usize)).collect();
                let iface = alloc_ctor(0, 4, 1);
                ctor_set(iface, 0, mk_string(&CStr::from_ptr(it.name).to_string_lossy()));
                ctor_set(iface, 1, mk_array(&mac));
                ctor_set(iface, 2, addr);
                ctor_set(iface, 3, mask);
                *ctor_scalar(iface, 4, 0) = it.is_internal as u8;
                out.push(iface);
            }
        }
        unsafe { uv_free_interface_addresses(info, count) };
        ok(mk_array(&out))
    }
}
